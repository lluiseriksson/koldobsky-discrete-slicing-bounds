#!/usr/bin/env python3
"""
Audit paper/main.tex for:
  1. Zero em/en dashes (--, ---, \u2013, \u2014)
  2. Zero accented Lluis (Llu\u00eds, Llu\'is, Llu\\'i)
  3. Zero informal/scratch phrases or forbidden Lean overclaims ("axiom-free", "no axioms")
  4. Digit-for-digit consistency between verify/certificates.json and paper/main.tex
  5. Exact presence of all 29 audited Lean declaration names in Table 4
"""

import json
import pathlib
import re
import sys

REPO = pathlib.Path(__file__).resolve().parent.parent
tex = (REPO / "paper" / "main.tex").read_text(encoding="utf-8")
certs = json.loads((REPO / "verify" / "certificates.json").read_text(encoding="utf-8"))

errors = []

# 1. Zero em/en dashes in prose/text
if "\u2013" in tex or "\u2014" in tex:
    errors.append("Found Unicode en/em dash in paper/main.tex")
if "--" in tex:
    errors.append("Found ASCII '--' dash in paper/main.tex")

# 2. Zero accented Lluis
for bad in ["Llu\u00eds", "Llu\\'i", "Llu\\'{\\i}"]:
    if bad in tex:
        errors.append(f"Found accented Lluis pattern: {bad}")
if "Lluis Eriksson" not in tex:
    errors.append("Missing canonical author 'Lluis Eriksson' in paper/main.tex")

# 3. Zero informal scratch notes or forbidden Lean overclaims
for bad in ["Wait:", "Better:", "axiom-free", "no axioms", "optimal linear order"]:
    if bad.lower() in tex.lower():
        errors.append(f"Found forbidden string in paper/main.tex: {bad}")

# 4. Digit-for-digit cross-check of Table 2 (k = 2..19 prism table)
for row in certs["theorem3_oblique_prism"]["k2_to_19_table"]:
    k = row["k"]
    num = str(row["two_ln_k_lo_milli"])
    dec = f"{row['Q_k_lb_floor_1e6'] / 1000000:.6f}"
    if num not in tex:
        errors.append(f"Missing two_ln_k_lo_milli={num} (k={k}) in paper/main.tex")
    if dec not in tex:
        errors.append(f"Missing Q_k_lb_floor_1e6={dec} (k={k}) in paper/main.tex")

# 5. Digit-for-digit cross-check of Table 3 (ellipsoid bounds)
for item in certs["theorem2_covering"]["ellipsoid_Q_k_explicit_bounds"]:
    if item["tau"] not in tex:
        errors.append(f"Missing ellipsoid tau={item['tau']} in paper/main.tex")
    if str(item["ub_ceil"]) not in tex:
        errors.append(f"Missing ellipsoid ub_ceil={item['ub_ceil']} in paper/main.tex")

# 6. Cross-check k=20 analytic threshold constants and Minor-2 constant 2.22
for val_str in ["1.570523", "1.790335", "1.216067", "1.386294", "1.273240", "2.22"]:
    if val_str not in tex:
        errors.append(f"Missing threshold constant {val_str} in paper/main.tex")

# 7. Cross-check all 29 Lean declaration names from AuditAxioms.lean appear in paper/main.tex
audit_lean = (REPO / "lean" / "AuditAxioms.lean").read_text(encoding="utf-8")
decl_names = [
    m.group(1).split(".")[-1]
    for m in re.finditer(r"#print axioms\s+([A-Za-z0-9_.]+)", audit_lean)
]
assert len(decl_names) == 29, f"Expected 29 audited declarations, found {len(decl_names)}"
for dn in decl_names:
    escaped = dn.replace("_", "\\_")
    if escaped not in tex:
        errors.append(f"Missing Lean declaration {dn} in paper/main.tex")

if errors:
    for e in errors:
        print("ERROR:", e)
    sys.exit(1)

print("TEX_SYNC_AND_STYLE_ALL_PASS (29/29 Lean decls synced)")
