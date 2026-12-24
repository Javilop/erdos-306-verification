"""Audit the two FC declarations and all twenty statement/solution pairs."""
import re

RESTORE = [("0 ≤ q →", "0 < q →"), ("Ω (n i) = 4", "Ω (n i) = 3"), ("2 ≤ w", "3 ≤ w")]


def words(s):
    return " ".join(s.split())


def header(text, name):
    hits = re.findall(r"^theorem " + re.escape(name) + r"(?=\s)(.*?)(?=\s+:=)", text, re.S | re.M)
    if len(hits) != 1:
        raise ValueError(f"{name} must occur once")
    return words(hits[0])


def compare(folder, catalogue, adapter):
    fc = catalogue["306.lean"]
    solution = (folder / "Solution.lean").read_text()
    challenge = (folder / "Challenge.lean").read_text()
    audit = (folder / "AxiomAudit.lean").read_text()
    names = re.findall(r"^theorem (\w+)\s", solution, re.M)
    if len(set(names)) != 20 or names != re.findall(r"^theorem (\w+)\s", challenge, re.M):
        raise ValueError("The list of exported results changed")
    for name in names:
        if header(solution, name) != header(challenge, name):
            raise ValueError(f"Challenge mismatch for {name}")
        command = "#print axioms Erdos306.Palomar." + name
        if audit.splitlines().count(command) != 1 or adapter.splitlines().count(command) != 1:
            raise ValueError(f"Missing axiom report for {name}")
    main = "erdos_306"
    variant = "erdos_306.variants.integer_three_primes"
    for name in [main, variant]:
        if header(fc, name) != header(adapter, name):
            raise ValueError(f"Catalogue mismatch for {name}")
    if header(solution, "erdos_306_formal_conjectures") != header(fc, main):
        raise ValueError("The upstream direct statement changed")
    if header(solution, "erdos_306") != ": True ↔ " + header(fc, main)[2:]:
        raise ValueError("The upstream True equivalence changed")
    # Only the two proofs that the displayed indices are in range differ.
    explicit = header(solution, "erdos_306_variants_integer_three_primes")
    for proof in ["Nat.lt_succ_of_lt hik", "Nat.succ_lt_succ hik"]:
        if explicit.count(proof) != 1:
            raise ValueError(f"Expected index proof {proof}")
        explicit = explicit.replace(proof, "by omega")
    if explicit != header(fc, variant):
        raise ValueError("The three-prime target changed")
    for name, before, after in [
            (main, "0 < q", "0 ≤ q"), (main, "Squarefree q.den", "True"),
            (main, "StrictMono n", "Monotone n"), (main, "n 0 = 1", "n 0 = 2"),
            (variant, "Ω (n i) = 3", "Ω (n i) = 4"), (variant, "i < k", "i ≤ k")]:
        if header(adapter.replace(before, after), name) == header(fc, name):
            raise ValueError(f"Undetected change to {before}")
    print("Matched 20 statement pairs, both catalogue goals and six mutations.")
