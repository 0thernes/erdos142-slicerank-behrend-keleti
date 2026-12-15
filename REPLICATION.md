# Independent Replication Protocol — `SliceRankBehrendChasm`

## Prerequisites
- Lean 4 toolchain: `leanprover/lean4:v4.35.0` (zero Mathlib required!)
- Independent Rust kernel (optional, bundled with Lean 4.35.0 multi-kernel tools): `leanexport` + `nanoda_bin`
- Tectonic (for PDF rebuild): `tectonic -X compile paper/main.tex --outdir paper/build`

## 1. Build and Multi-Kernel Verify Lean 4 Proofs
```bash
lake build && lake env lean -DwarningAsError=true SliceRankBehrendChasm/VerifyAxioms.lean && lake env lean -DwarningAsError=true lean/Solution.lean && lake env leanchecker --fresh SliceRankBehrendChasm
```
Expected result: exit code `0`, zero warnings, zero `sorry`, axioms strictly within:
`Strictly within [propext, Classical.choice, Quot.sound] (10/10 main theorems, self-contained abstract `FieldOps F`)`.

## 2. Run Independent Non-Lean Oracle
```bash
python3 scripts/verify_slicerank_behrend.py
```

## 3. Verify Cryptographic Checksums
```bash
sha256sum -c CHECKSUMS.sha256
```
