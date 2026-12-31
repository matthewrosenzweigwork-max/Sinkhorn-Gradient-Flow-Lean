"""Reads Lean files of this repository as lists of commands. It knows the layout used here (every command starts at the left margin); it is
not a parser of Lean. Used by check-sources.py and check-axioms.py."""
import hashlib, re
KINDS = "theorem|lemma|def|abbrev|structure|instance|inductive|class|macro|opaque"
MOD = r"(?:@\[[^\]]*\]\s*)*(?:(?:noncomputable|private|protected|local|scoped|public|nonrec|partial) )*"
HEAD = re.compile(rf"^{MOD}({KINDS})\b\s*(?:\(priority := [^)]*\) )?((?:[^\s:({{\[.]|\.(?!\{{))*)", re.M)
def blank(t):
    """comments and strings replaced by blanks of the same shape"""
    out, i, n = list(t), 0, len(t)
    def wipe(a, b):
        for k in range(a, b):
            if out[k] != "\n": out[k] = " "
    while i < n:
        if t.startswith("/-", i):
            j, d = i + 2, 1
            while d:
                a, b = t.find("/-", j), t.find("-/", j)
                if 0 <= a < b: d += 1; j = a + 2
                else: d -= 1; j = b + 2
            wipe(i, j); i = j
        elif t.startswith("--", i): j = t.find("\n", i); j = n if j < 0 else j; wipe(i, j); i = j
        elif t[i] == '"': 
            j = i + 1
            while t[j] != '"': j += 2 if t[j] == "\\" else 1
            wipe(i, j + 1); i = j + 1
        else: i += 1
    return "".join(out)
START = re.compile(rf"^(?:@\[|{MOD}(?:{KINDS})\b|(?:local |scoped )?notation\b|(?:noncomputable |public )?section\b|namespace\b|end\b|open\b|variable\b|include\b|omit\b|universe\b|set_option\b|attribute\b|module\b|(?:public )?(?:meta )?import\b)", re.M)
def commands(t):
    """list of dicts: kind (decl or first word), text with docstring, line numbers a..b (1-based), name as written; `... in` prefixes belong to the next command"""
    b = blank(t); st = [m.start() for m in START.finditer(b)]; res = []
    # a docstring directly before a command belongs to it
    docs = [(m.start(), m.end()) for m in re.finditer(r"/--.*?-/\s*", t, re.S)]
    ends = {e: s for s, e in docs}
    i = 0
    while i < len(st):
        a = st[i]; j = i
        while True:  # prefixes: attributes alone on lines, `open Classical in`, `omit h in`
            e = st[j + 1] if j + 1 < len(st) else len(b); body = b[st[j]:e].rstrip()
            if re.fullmatch(r"(?:@\[[^\]]*\]\s*)+", body) or re.match(r"(?:open|omit|include|set_option|variable)\b", body) and re.search(r"\bin$", body): j += 1
            else: break
        e = st[j + 1] if j + 1 < len(st) else len(b); body = b[a:e].rstrip(); end = a + len(body)
        last = b[st[j]:e]; h = HEAD.match(last)
        # comments between commands are not part of either; a docstring may also stand after `open ... in`
        s = ends.get(a, a)
        k = h.group(1) if h else re.match(r"\S+(?: section)?", re.sub(r"^(?:@\[[^\]]*\]\s*)+", "", last)).group(0)
        res.append(dict(kind="decl" if h else k, word=k, name=h.group(2) if h else None, s=s, e=end, head=st[j], text=t[s:end], a=t.count("\n", 0, s) + 1, b=t.count("\n", 0, end) + 1))
        i = j + 1
    return res
def cut(text, head):
    """end of the signature of a theorem: offset of the `:=` that starts the proof (head = offset of the declaration in text)"""
    b = blank(text); d = 0; i = head
    while i < len(b):
        c = b[i]
        if c in "([{⟨⟦⌊⌈": d += 1
        elif c in ")]}⟩⟧⌋⌉": d -= 1
        elif d == 0 and b.startswith(":=", i):
            pre = b[head:i]; m = list(re.finditer(r"(?<![\w.])(let|have|haveI|letI|set)\s", pre))
            if not (m and ":=" not in pre[m[-1].start():] and ";" not in pre[m[-1].start():]): return i
        elif d == 0 and b.startswith("\n  | ", i): return i
        i += 1
    raise ValueError(text[:200])
def full(cmds):
    """adds to each declaration its full name (public or private) and the stack of context commands above it"""
    stack = [[]]; names = []
    for c in cmds:
        w = c["text"].split()
        k = c["word"]
        if c["kind"] == "decl":
            ns = ".".join(n for n in names if n); c["ns"] = ns
            nm = c["name"] or ""
            c["full"] = nm[7:] if nm.startswith("_root_.") else (ns + "." + nm if ns and nm else nm or None)
            c["private"] = bool(re.search(r"\bprivate\b", blank(c["text"]).split(c["word"])[0]))
            c["ctx"] = [x for f in stack for x in f]
        elif k in ("namespace",): stack.append([c]); names.append(w[1])
        elif k.endswith("section"): stack.append([c]); names.append("")
        elif k == "end": stack.pop(); names.pop()
        elif k in ("module", "import", "public"): pass
        else: stack[-1].append(c)
    return cmds
def statement(c):
    """the text of a declaration without comments, blanks collapsed; of a theorem only the statement; prefixes `open ... in` and the
    namespace in the name of a theorem are left out"""
    t = blank(c["text"]); h = c["head"] - c["s"]
    if c["word"] in ("theorem", "lemma"):
        t = t[h:cut(c["text"], h)]; t = re.sub(rf"^({MOD}(?:theorem|lemma)\s+)SGF\.", r"\1", t)
    return " ".join(re.sub(r"@\[(?:no_)?expose\]|\bpublic\b", " ", t).split())
def digest(c): return hashlib.sha256(statement(c).encode()).hexdigest()
