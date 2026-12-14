import P.M74841
import P.M23488

section

noncomputable section
namespace w439130.w966260.w930355
open w439130 w439130.w966260.Core MvPolynomial NumberField IsDedekindDomain

def w526300 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

def v721114 (X b : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop := P.totalDegree ≤ b ∧ w526300 P ≤ X ^ b

def w901085 (X b : ℕ) {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ b ∧ ∀ k, v721114 X b (q.coeff k)

def w158794 (X b : ℕ) {s : ℕ} {Φ B : Type} (𝓜 : v827334 Empty s Φ B) : Prop :=
  v721114 X b 𝓜.dl ∧ w901085 X b 𝓜.W ∧ (∀ f, w901085 X b (𝓜.el f) ∧ w901085 X b (𝓜.mp f)) ∧ ∀ β,
      v721114 X b (𝓜.P β)

section Symbols
variable {L : Type} [Field L]

def w228258 : Fin 3 → L → L := ![fun x => x, fun x => 1 - x, fun x => x⁻¹]

def w172581 : Fin 3 → L → L := ![fun _ => 1, fun _ => -1, fun x => -(x ^ 2)⁻¹]

structure v719381 (d : ℕ) where
  perm : Equiv.Perm (Fin d)
  coord : Fin 3
  start : Fin d
  w236555 : Fin d.factorial
  shift : Bool
deriving DecidableEq, Fintype

variable {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L)

def v719381.w225876 (b : v719381 d) : Prop := b.shift = true → (b.w236555 : ℕ) = 0

def v719381.v929462 (b : v719381 d) : L :=
  (∑ j ∈ Finset.range d.factorial, ζ ^ (j * (b.w236555 : ℕ)) * w228258 b.coord
      (x ((b.perm ^ j) b.start))) +
    if b.shift then 1 else 0

def v719381.val (b : v719381 d) : L := b.v929462 ζ x ^ d.factorial

def v719381.w466165 (b : v719381 d) : Fin s → L :=
  ∑ j ∈ Finset.range d.factorial,
    (ζ ^ (j * (b.w236555 : ℕ)) * w172581 b.coord (x ((b.perm ^ j) b.start))) • g
        ((b.perm ^ j) b.start)

def v882934 (H : Fin s → v719381 d) : L :=
  (Matrix.of fun a => ((d.factorial : L) / (H a).v929462 ζ x) • (H a).w466165 ζ x g).det

structure w597018 : Prop where
  prim : IsPrimitiveRoot ζ d.factorial
  ne : ∀ i, x i ≠ 0 ∧ x i ≠ 1
  w118474 : ∀ b : v719381 d, b.w466165 ζ x g ≠ 0 → b.v929462 ζ x ≠ 0

def w140551 [NumberField L] (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) : Prop :=
  γ ζ = ζ ∧ ∀ i, γ (x i) = x (π i)

end Symbols

section w262670
variable {L : Type} [Field L] [NumberField L]

def w401505 {d s : ℕ} (ζ : L) (x : Fin d → L) (w : w682678 L) (H : Fin s → v719381 d) : ℝ := by
  classical exact if ∀ a, w.valuation L ((H a).v929462 ζ x) = 1 then 0 else 1

def w081247 (w : w682678 L) (γ : L ≃ₐ[ℚ] L) : Prop :=
  w827422 w γ ∧ ∀ h, w827422 w h → h ∈ Subgroup.zpowers γ

end w262670

def w551459 : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] {d s : ℕ}
    (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (ζ : L) (g : Fin d → Fin s → L) (A : Fin s → Fin d),
    Module.finrank ℚ F = d → w597018 ζ (fun i => σ i x₀) g → (Matrix.of fun a => g (A a)).det ≠ 0 →
    ∃ (w : Nat.Primes → w682678 L) (H : Nat.Primes → Fin s → v719381 d) (τ : L →+* ℂ)
        (w573637 : Fin s → v719381 d),
      (∀ q : Nat.Primes, Over (w q) q ∧ v882934 ζ (fun i => σ i x₀) g (H q) ≠ 0 ∧
          (∀ a, (H q a).w225876) ∧
        ((q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) → ∀ a, (H q a).perm = 1) ∧
        (Nat.card (L ≃ₐ[ℚ] L) < q → ∃ γ π, w081247 (w q) γ ∧ w140551 ζ (fun i => σ i x₀) γ π ∧ ∀ a,
            (H q a).perm = π)) ∧
      v882934 ζ (fun i => σ i x₀) g w573637 ≠ 0 ∧ (∀ a, (w573637 a).perm = 1 ∧ (w573637 a).w225876) ∧
      s * (w351061.ht x₀ - w351061.w647290 x₀ - Real.log |(discr F : ℝ)| / d) -
          4 * (s + 1) * (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 ≤
        (∑ᶠ q : Nat.Primes, (-w628036 (w q) q (v882934 ζ (fun i => σ i x₀) g (H q)) -
          w401505 ζ (fun i => σ i x₀) (w q) (H q)) * Real.log (q : ℕ)) +
          Real.log ‖τ (v882934 ζ (fun i => σ i x₀) g w573637)‖

def w331583 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] {d : ℕ} (ζ : L) (x : Fin d → L) (γ : L ≃ₐ[ℚ] L)
      (b : v719381 d),
    IsPrimitiveRoot ζ d.factorial → b.w225876 → w140551 ζ x γ b.perm → γ (b.val ζ x) = b.val ζ x

abbrev Frame (d s : ℕ) := Fin s → Option (v719381 d)

abbrev w747716 (d s : ℕ) (S : Finset (Frame d s)) : Type :=
  Bool × (Fin s ⊕ v719381 d ⊕ v719381 d ⊕ Fin d × Bool ⊕ Fin d × Fin s ⊕ Unit ⊕ S × Fin 3)

structure w191277 {s : ℕ} {Φ B : Type} (𝓜 : v827334 Empty s Φ B) (b : ℕ) (t : Fin s → ℚ) (L : Type)
    [Field L]
    [NumberField L] (ϑ : L) : Prop where
  w765667 : 𝓜.w165908 Empty.elim
  ne : w294026 Empty.elim t 𝓜.dl ≠ 0
  sep : ∀ f, ((𝓜.mp f).map (w294026 Empty.elim t)).Separable
  card : Nat.card (L ≃ₐ[ℚ] L) ≤ b
  split : (𝓜.W.map (w294026 Empty.elim fun i => (t i : L))).Splits ∧
    ∀ f, ((𝓜.mp f).map (w294026 Empty.elim fun i => (t i : L))).Splits
  root : w634623 Empty.elim (fun i => (t i : L)) ϑ 𝓜.W = 0

def w811703 (d : ℕ) (w927159 : ℕ → ℕ) (w668957 : ℕ → ℕ → ℕ) : Prop :=
  ∀ (s : ℕ) (S : Finset (Frame d s)) (𝓜 : v827334 Empty s (w747716 d s S) S) (X b m : ℕ) (J : ℝ)
      (t : Fin s → ℚ)
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (w : Nat.Primes → w682678 L)
    (β : Nat.Primes → S)
    (τ : L →+* ℂ) (βi : S),
    0 < s → s ≤ d → d ≤ b → 2 ≤ X → w158794 X b 𝓜 → w668957 b m * Real.log X ≤ J →
        w191277 𝓜 b t L ϑ →
    (∀ i, Height.logHeight₁ (t i) ≤ b * J) →
    (∀ q : Nat.Primes, Over (w q) q ∧ (b < (q : ℕ) → ∀ i,
        w581013 (w q) (𝓜.val Empty.elim t ϑ (𝓜.fr (β q) i)))) →
    J / b ≤ (∑ᶠ q : Nat.Primes, (w628036 (w q) q (𝓜.val Empty.elim t ϑ (𝓜.w353116 (β q))) -
        𝓜.v874003 Empty.elim t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
      Real.log ‖τ (𝓜.val Empty.elim t ϑ (𝓜.w353116 βi))‖ →
    v667774 (w927159 b) m J t

def w913974 {F : Type} [Field F] [NumberField F] (d : ℕ) (x₀ : F) : Fin d → ℚ :=
  fun i => (Algebra.lmul ℚ F x₀).charpoly.coeff i

def w739731 (X κ : ℕ) {s : ℕ} (t : Fin s → ℚ) : Prop :=
  ∃ H : MvPolynomial (Fin s) ℤ, H ≠ 0 ∧ v721114 X κ H ∧ aeval t H = 0

structure v750023 (X b s r : ℕ) {d : ℕ} (a : Fin d → ℚ) where
  left : Matrix (Fin s ⊕ Fin r) (Fin d) ℤ
  right : Matrix (Fin d) (Fin s ⊕ Fin r) ℤ
  inv : left * right = 1 ∧ right * left = 1 ∧ (∀ i j, (left i j).natAbs ≤ X ^ b) ∧ ∀ i j,
      (right i j).natAbs ≤ X ^ b
  scale : ℤ
  w087159 : scale ≠ 0 ∧ scale.natAbs ≤ X ^ b
  eqn : Fin r → Polynomial (MvPolynomial (Fin s) ℤ)
  w211844 : ∀ i, (eqn i).Monic ∧ w901085 X b (eqn i) ∧
    (eqn i).eval₂ (aeval fun j => ∑ l, (left (.inl j) l : ℚ) * a l).toRingHom
      (scale * ∑ l, (left (.inr i) l : ℚ) * a l) = 0

def v750023.v812463 {X b s r d : ℕ} {a : Fin d → ℚ} (S : v750023 X b s r a) : Fin s → ℚ :=
  fun j => ∑ l, (S.left (.inl j) l : ℚ) * a l

def w757616 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
      (S : v750023 X b s r (w913974 d x₀)),
    Module.finrank ℚ F = d → 2 ≤ X → d ≤ b → Real.log X ≤ w351061.ht x₀ →
    ∀ i, Height.logHeight₁ (S.v812463 i) ≤ G b * w351061.ht x₀

def w344966 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
      (S₀ : v750023 X b s r (w913974 d x₀)),
    Module.finrank ℚ F = d → s + r = d → x₀ ≠ 0 → x₀ ≠ 1 → 2 ≤ X → d ≤ b → 0 < s →
    w739731 X (G b) S₀.v812463 ∨
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (σ : Fin d ≃ (F →ₐ[ℚ] L))
        (ζ ϑ : L)
      (g : Fin d → Fin s → L) (A : Fin s → Fin d) (S : Finset (Frame d s))
      (𝓜 : v827334 Empty s (w747716 d s S) S),
      w158794 X (G b) 𝓜 ∧ w191277 𝓜 (G b) S₀.v812463 L ϑ ∧ w597018 ζ (fun i => σ i x₀) g ∧
      (Matrix.of fun a => g (A a)).det ≠ 0 ∧
      ∀ H : Fin s → v719381 d, v882934 ζ (fun i => σ i x₀) g H ≠ 0 →
          ∃ (β : S) (π : Equiv.Perm (Fin s)),
        (∀ a, 𝓜.val Empty.elim S₀.v812463 ϑ (𝓜.fr β a) = (H (π a)).val ζ fun i => σ i x₀) ∧
        (𝓜.val Empty.elim S₀.v812463 ϑ (𝓜.w353116 β) * v882934 ζ (fun i => σ i x₀) g H) ^ 2 = 1

end w439130.w966260.w930355

end

end

section

namespace w439130.w966260.w930355

theorem w919894 {X X' b b' : ℕ} (hX : 1 ≤ X) (w477127 : X ≤ X') (hb : b ≤ b') :
    X ^ b ≤ X' ^ b' :=
  (Nat.pow_le_pow_right hX hb).trans (Nat.pow_le_pow_left w477127 b')

theorem v721114.mono {X X' b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : v721114 X b P) (hX : 1 ≤ X)
    (w477127 : X ≤ X') (hb : b ≤ b') : v721114 X' b' P :=
  ⟨h.1.trans hb, h.2.trans (w919894 hX w477127 hb)⟩

theorem w901085.mono {X X' b b' : ℕ} {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : w901085 X b q) (hX : 1 ≤ X) (w477127 : X ≤ X') (hb : b ≤ b') : w901085 X' b' q :=
  ⟨h.1.trans hb, fun k => (h.2 k).mono hX w477127 hb⟩

def v750023.mono {X X' b b' s r d : ℕ} {a : Fin d → ℚ} (S : v750023 X b s r a) (hX : 1 ≤ X)
    (w477127 : X ≤ X')
    (hb : b ≤ b') : v750023 X' b' s r a where
  left := S.left
  right := S.right
  inv := ⟨S.inv.1, S.inv.2.1, fun i j => (S.inv.2.2.1 i j).trans (w919894 hX w477127 hb),
    fun i j => (S.inv.2.2.2 i j).trans (w919894 hX w477127 hb)⟩
  scale := S.scale
  w087159 := ⟨S.w087159.1, S.w087159.2.trans (w919894 hX w477127 hb)⟩
  eqn := S.eqn
  w211844 := fun i => ⟨(S.w211844 i).1, (S.w211844 i).2.1.mono hX w477127 hb, (S.w211844 i).2.2⟩

end w439130.w966260.w930355

end

section

noncomputable section
namespace w439130.w966260.w930355
open MvPolynomial IntermediateField

abbrev w222586 (s : ℕ) := MvPolynomial (Fin s) ℤ
abbrev w932981 (s : ℕ) := FractionRing (w222586 s)
abbrev w384117 (s : ℕ) := AlgebraicClosure (w932981 s)
abbrev w246491 (s : ℕ) := IntermediateField (w932981 s) (w384117 s)

def w577011 {s : ℕ} (K : w246491 s) (i : Fin s) : K :=
  algebraMap (w932981 s) K (algebraMap (w222586 s) (w932981 s) (MvPolynomial.X i))

structure w297992 {s : ℕ} (K : w246491 s) where
  D : Fin s → Derivation ℤ K K
  coord : ∀ i j, D i (w577011 K j) = if i = j then 1 else 0

def w297992.det {s : ℕ} {K : w246491 s} (𝒟 : w297992 K) (v : Fin s → K) : K :=
  (Matrix.of fun a i => 𝒟.D i (v a)).det

end w439130.w966260.w930355

end

end

section

noncomputable section
namespace w439130.w966260.w930355
open MvPolynomial

variable {σ : Type}

theorem w567830 {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)} (h : P.support ⊆ S) :
    w526300 P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

theorem w187810 (P Q : MvPolynomial σ ℤ) : w526300 (P + Q) ≤ w526300 P + w526300 Q := by
  classical
  rw [w567830 (support_add (p := P) (q := Q)),
    w567830 (Finset.subset_union_left (s₂ := Q.support)),
    w567830 (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by rw [MvPolynomial.coeff_add]; exact Int.natAbs_add_le _ _

theorem w423254 (P : MvPolynomial σ ℤ) : w526300 (-P) = w526300 P := by
  simp [w526300, support_neg, MvPolynomial.coeff_neg, Int.natAbs_neg]

theorem w289370 (m : σ →₀ ℕ) (c : ℤ) : w526300 (monomial m c) = c.natAbs := by
  classical
  unfold w526300
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [MvPolynomial.coeff_monomial]

theorem w802252 : w526300 (0 : MvPolynomial σ ℤ) = 0 := by simp [w526300]

theorem w775602 : w526300 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, w289370]; rfl

theorem w856059 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w526300 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, w526300 (f j) := by
  classical
  refine Finset.induction_on s (by simp [w802252]) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (w187810 _ _).trans (Nat.add_le_add_left ih _)

theorem w748342 (P Q : MvPolynomial σ ℤ) : w526300 (P * Q) ≤ w526300 P * w526300 Q := by
  calc w526300 (P * Q)
      = w526300 (∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) := by
        congr 1
    _ ≤ ∑ a ∈ P.support, w526300 (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) :=
        w856059 _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (w856059 _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun b _ => w289370 _ _))
    _ = w526300 P * w526300 Q := by
        unfold w526300
        rw [Finset.sum_mul]
        simp only [Int.natAbs_mul, Finset.mul_sum]

theorem w473754 (P : MvPolynomial σ ℤ) (k : ℕ) : w526300 (P ^ k) ≤ w526300 P ^ k := by
  induction k with
  | zero => simp [w775602]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (w748342 _ _).trans (Nat.mul_le_mul_right _ ih)

theorem w192587 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w526300 (∏ j ∈ s, f j) ≤ ∏ j ∈ s, w526300 (f j) := by
  classical
  refine Finset.induction_on s (by simp [w775602]) ?_
  intro a s ha ih
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact (w748342 _ _).trans (Nat.mul_le_mul_left _ ih)

theorem w336911 {τ : Type} {X b : ℕ} (Q : σ → MvPolynomial τ ℤ)
    (hQ : ∀ i, v721114 X b (Q i))
    (m : σ →₀ ℕ) (c : ℤ) :
    (aeval Q (monomial m c)).totalDegree ≤ b * m.sum (fun _ e => e) ∧
      w526300 (aeval Q (monomial m c)) ≤ c.natAbs * X ^ (b * m.sum fun _ e => e) := by
  rw [aeval_monomial, algebraMap_eq]
  have w728137 : m.prod (fun i k => Q i ^ k) = ∏ i ∈ m.support, Q i ^ m i := rfl
  have w795580 : (m.sum fun _ e => e) = ∑ i ∈ m.support, m i := rfl
  rw [w728137, w795580]
  constructor
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, Finset.mul_sum]
    refine (totalDegree_finset_prod _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (totalDegree_pow _ _).trans ?_
    rw [mul_comm b]
    exact Nat.mul_le_mul_left _ (hQ i).1
  · refine (w748342 _ _).trans ?_
    rw [C_apply, w289370]
    refine Nat.mul_le_mul_left _ ((w192587 _ _).trans ?_)
    calc ∏ i ∈ m.support, w526300 (Q i ^ m i) ≤ ∏ i ∈ m.support, (X ^ b) ^ m i :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
            (fun i _ => (w473754 _ _).trans (Nat.pow_le_pow_left (hQ i).2 _))
      _ = X ^ (b * ∑ i ∈ m.support, m i) := by
          simp_rw [← pow_mul]
          rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]

end w439130.w966260.w930355

end

end

section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.w249689
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.Core w439130.w966260.v542217

def w683356 {φ R : Type} [One R] (v : R) (u : φ → R) : ℕ → Option φ → R
  | 1, none => 1
  | 1, some f => u f
  | _, none => v
  | _, some _ => 1

def w710782 : Prop := ∀ (φ : Type) [Fintype φ] (cls : Nat.Primes → φ) (a d : φ → ℤ) (b : ℤ), b ≠ 0 →
    (∀ f, a f ≠ 0 ∧ d f ≠ 0) →
  (∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) →
  ∃ u A B lam mu : φ → ℤ, (∀ f, 0 < u f ∧ A f * u f * b = B f * a f ∧
      lam f * B f * d f + mu f * u f = 1 ∧
      v023688 (u f) ≤ v023688 (a f) ∧ v023688 (A f) ≤ v023688 (a f) ∧ v023688 (B f) ≤ v023688 b ∧ v023688 (lam f) ≤ v023688 (a f) ∧
               v023688 (mu f) ≤ v023688 b + v023688 (d f) + 1) ∧
    Pairwise (fun f f' => IsCoprime (u f) (u f')) ∧
    ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤ ∑ f, v023688 (u f)
abbrev v810589 (σ ν φ : Type) : Type := Option (σ ⊕ ν) ⊕ Option φ ⊕ φ × Fin 3
section
variable {σ ν ζ φ : Type} [Fintype φ] [DecidableEq φ] (k a : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ)
  (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν)
def v454453 (σ ν : Type) (T : Finset φ) : MvPolynomial (v810589 σ ν φ) ℤ :=
  X (.inl none) * (∏ f : Option φ, X (.inr (.inl f))) * ∏ f ∈ T, X (.inr (.inr (f, 0)))
end

end w439130.w966260.w249689

end

end
