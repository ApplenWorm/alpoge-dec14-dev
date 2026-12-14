import P.M71128
import P.M30367

noncomputable section
namespace w439130.w618655.w059468
open w902588 IntermediateField w584360
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [w030724 k K] (L : w325526)

omit [w030724 k K] in
theorem w872734 (a b : ℤ) (D1 D2 : v211053 k K) :
    v211053.v957260 (a • D1 + b • D2) = a * D1.v957260 + b * D2.v957260 := by
  unfold v211053.v957260
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_smul_index' (fun _ => rfl), Finsupp.sum_smul_index' (fun _ => rfl)]
  simp only [Finsupp.sum, smul_eq_mul, Finset.mul_sum]

omit [w030724 k K] in
theorem w073840 (D : v211053 k K) (h : 0 ≤ D) : 0 ≤ D.v957260 :=
  Finset.sum_nonneg fun P _ => by simpa using Finsupp.le_def.mp h P

include L

theorem w830022 {P : w877358 k K} {a : ℤ} {f : K} (h : P.v494659 a f) (m : ℕ) :
    P.v494659 (m * a) (f ^ m) := by
  induction m with
  | zero => simpa using w133803 L P 1
  | succ m ih =>
    rw [pow_succ]
    have := w058150 L ih h
    push_cast
    convert this using 2; ring

theorem w554033 {x y : K} (hP : w300994) (hxc : ∀ c : k, x ≠ algebraMap k K c)
    (htop : adjoin k ({x, y} : Set K) = ⊤) (n : ℕ) (hN : Module.finrank k⟮x⟯ K ≤ n)
    (hy : w668302 k y ≤ n) : w236986 k K ≤ n ^ 2 := by
  have hPl := hP k K
  obtain ⟨hrk, hpos⟩ := hPl.rank x hxc
  obtain ⟨w213904, w728580, w917538, hxE⟩ := (hPl.le x (w668302 k x)).mp le_rfl
  obtain ⟨w860522, w808140, w123394, w716559⟩ := (hPl.le y (w668302 k y)).mp le_rfl
  have w198406 : w668302 k x ≤ w213904.v957260.toNat :=
    (hPl.le x _).mpr ⟨w213904, w728580, Int.self_le_toNat _, hxE⟩
  set N := Module.finrank k⟮x⟯ K with w902749
  set g := w236986 k K with hg
  have w750886 : 0 ≤ w860522.v957260 := w073840 w860522 w808140
  let E : v211053 k K := ((2 * g : ℕ) : ℤ) • w213904 + ((N : ℤ) - 1) • w860522
  have w549245 : E.v957260 = ((2 * g : ℕ) : ℤ) * w213904.v957260 + ((N : ℤ) - 1) * w860522.v957260 := w872734 _ _ _ _
  have w203611 : ∀ P, E P = ((2 * g : ℕ) : ℤ) * w213904 P + ((N : ℤ) - 1) * w860522 P := by
    intro P; simp [E]
  have hmem : ∀ p : Fin (2 * g + 1) × Fin N, x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ) ∈ w169090 k E := by
    intro p
    rw [L.w335429 k K]
    intro P
    have hx := (L.w335429 k K w213904 x).mp hxE P
    have hy' := (L.w335429 k K w860522 y).mp w716559 P
    have h1 := w058150 L (w830022 L hx p.1) (w830022 L hy' p.2)
    apply w826404 L h1
    have a1 : 0 ≤ w213904 P := by simpa using Finsupp.le_def.mp w728580 P
    have a2 : 0 ≤ w860522 P := by simpa using Finsupp.le_def.mp w808140 P
    have w747348 : ((p.1 : ℕ) : ℤ) ≤ ((2 * g : ℕ) : ℤ) := by have := p.1.2; omega
    have w583709 : ((p.2 : ℕ) : ℤ) ≤ (N : ℤ) - 1 := by have := p.2.2; omega
    rw [w203611]
    nlinarith
  have hli := (w972785 L hxc htop).comp (fun p : Fin (2 * g + 1) × Fin N => ((p.1 : ℕ), p.2))
    (by intro a b h; simp only [Prod.mk.injEq] at h; exact Prod.ext (Fin.ext h.1) h.2)
  haveI := L.w581873 k K E
  have w382661 : LinearIndependent k (fun p : Fin (2 * g + 1) × Fin N =>
      (⟨x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ), hmem p⟩ : w169090 k E)) :=
    LinearIndependent.of_comp (w169090 k E).subtype hli
  have hcard := w382661.fintype_card_le_finrank
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard
  have c0 : (N : ℤ) ≤ w213904.v957260 := by omega
  have w905775 : (1 : ℤ) ≤ N := by omega
  have w619423 : 2 * (g : ℤ) - 2 < E.v957260 := by
    rw [w549245]; push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℤ) g) (by linarith : (0 : ℤ) ≤ w213904.v957260 - 1),
      mul_nonneg (by linarith : (0 : ℤ) ≤ (N : ℤ) - 1) w750886]
  have w181890 := L.w556807 k K E w619423
  rw [w549245] at w181890
  have c1 : (w213904.v957260 : ℤ) ≤ N := by omega
  have c2 : (N : ℤ) ≤ n := by exact_mod_cast hN
  have w915672 : (w860522.v957260 : ℤ) ≤ n := by omega
  have w383179 : ((2 * g + 1) * N : ℕ) ≤ Module.finrank k (w169090 k E) := hcard
  zify at w383179
  push_cast at w181890 w383179 ⊢
  nlinarith

end w439130.w618655.w059468
