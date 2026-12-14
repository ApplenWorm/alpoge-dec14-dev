import P.M72512
import P.M62833
import P.M23272
import P.M67809
import P.M49165
import P.M42678
import P.M54789
import P.M22837
import P.M84748

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973)
open w439130.V.v748001 (w714333 w130144)

section Graded
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S κ : Type} [Field K] [CommRing S] [Algebra K S]

private def v897839 (Φ : ℤ → Submodule K S) (ω : (v973332 fun _ : κ => m + 1) → ℤ) (γ : ℤ)
    (a : WittVector p (v129527 S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))

private def v556251 (Φ : ℤ → Submodule K S) (ω : (v973332 fun _ : κ => m + 1) → ℤ) : Prop :=
  (∀ γ (a b : WittVector p (v129527 S fun _ : κ => m + 1)), v897839 Φ ω γ a → v897839 Φ ω γ b →
    v897839 Φ ω γ (a + b) ∧ v897839 Φ ω γ (-a)) ∧
  ∀ γ γ' (a b : WittVector p (v129527 S fun _ : κ => m + 1)), v897839 Φ ω γ a → v897839 Φ ω γ' b →
    v897839 Φ ω (γ + γ') (a * b)

variable {Φ : ℤ → Submodule K S} {ω : (v973332 fun _ : κ => m + 1) → ℤ} {γ γ' : ℤ}
  {a b : WittVector p (v129527 S fun _ : κ => m + 1)}

private lemma w458345 (γ : ℤ) : v897839 (p := p) Φ ω γ 0 := fun j _ I => by
  simp [WittVector.zero_coeff]

omit [Fact p.Prime] in
private lemma v897839.mono (hΦ : Monotone Φ) (ha : v897839 Φ ω γ a) (h : γ' ≤ γ) :
    v897839 Φ ω γ' a := fun j hj I =>
  hΦ (sub_le_sub_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) _) (ha j hj I)

private lemma v897839.add (hC : v556251 (p := p) Φ ω) (ha : v897839 Φ ω γ a) (hb : v897839 Φ ω γ b) :
    v897839 Φ ω γ (a + b) := (hC.1 γ a b ha hb).1

private lemma v897839.v480196 (hC : v556251 (p := p) Φ ω) (ha : v897839 Φ ω γ a) : v897839 Φ ω γ (-a) :=
  (hC.1 γ a a ha ha).2

private lemma v897839.v593939 (hC : v556251 (p := p) Φ ω) (hΦ : Monotone Φ)
    (ha : v897839 Φ ω γ a) (hb : v897839 Φ ω γ' b) (h : 0 ≤ γ') : v897839 Φ ω γ (a * b) :=
  (hC.2 γ γ' a b ha hb).mono hΦ (by linarith)

private lemma v897839.w990769 (hC : v556251 (p := p) Φ ω) (hΦ : Monotone Φ)
    (hγ : 0 ≤ γ) (hb : v897839 Φ ω γ b) : ∀ a : ℕ, v897839 Φ ω γ ((1 + b) ^ a - 1)
  | 0 => by
    rw [pow_zero, sub_self]
    exact w458345 γ
  | a + 1 => by
    have ih := v897839.w990769 hC hΦ hγ hb a
    have e : (1 + b) ^ (a + 1) - 1 = ((1 + b) ^ a - 1) + (((1 + b) ^ a - 1) * b + b) := by ring
    rw [e]
    exact ih.add hC ((ih.v593939 hC hΦ hb hγ).add hC hb)

private lemma v897839.w017889 (hC : v556251 (p := p) Φ ω) (hΦ : Monotone Φ)
    (hγ : 0 ≤ γ) (hb : v897839 Φ ω γ b) :
    ∀ n : ℕ, v897839 Φ ω γ (∑ i ∈ Finset.range (n + 1), (-b) ^ i - 1)
  | 0 => by
    rw [zero_add, Finset.sum_range_one, pow_zero, sub_self]
    exact w458345 γ
  | n + 1 => by
    have ih := v897839.w017889 hC hΦ hγ hb n
    have e : ∑ i ∈ Finset.range (n + 1 + 1), (-b) ^ i - 1 =
        (∑ i ∈ Finset.range (n + 1), (-b) ^ i - 1) * (-b) + (-b) := by
      rw [Finset.sum_range_succ']
      simp only [pow_succ, ← Finset.sum_mul, pow_zero]
      ring
    rw [e]
    exact (ih.v593939 hC hΦ (hb.v480196 hC) hγ).add hC (hb.v480196 hC)

private lemma v897839.w286478 (hC : v556251 (p := p) Φ ω) (hΦ : Monotone Φ)
    (hγ : 0 ≤ γ) {h : WittVector p (v129527 S fun _ : κ => m + 1)} (hh : v897839 Φ ω γ h) (e : ℤ)
    (n : ℕ) : v897839 Φ ω γ (w700826 p h e (n + 1) - 1) := by
  have hA := hh.w990769 hC hΦ hγ e.toNat
  have hB := (hh.w017889 hC hΦ hγ n).w990769 hC hΦ hγ (-e).toNat
  have eq : w700826 p h e (n + 1) - 1 = ((1 + h) ^ e.toNat - 1) +
      (((1 + h) ^ e.toNat - 1) *
        ((1 + (∑ i ∈ Finset.range (n + 1), (-h) ^ i - 1)) ^ (-e).toNat - 1) +
        ((1 + (∑ i ∈ Finset.range (n + 1), (-h) ^ i - 1)) ^ (-e).toNat - 1)) := by
    rw [w700826]
    ring
  rw [eq]
  exact hA.add hC ((hA.v593939 hC hΦ hB hγ).add hC hB)

omit [Fact p.Prime] in
private lemma w995281 {o : κ} {j : ℕ} (hj : j < m + 1) :
    (w317477 p (fun _ : κ => m + 1) S o).coeff j = X (⟨(o, j), hj⟩ : v973332 fun _ : κ => m + 1) := by
  simp only [w317477, WittVector.coeff_mk, hj, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
private lemma w674806 (w313712 : (1 : S) ∈ Φ 0) (hω : ∀ v, ω v = p ^ v.1.2 * (γ - 2 * v.1.2))
    (o : κ) : v897839 Φ ω γ (w317477 p (fun _ : κ => m + 1) S o) := by
  classical
  intro j hj I
  have hj' : j < m + 1 := Nat.lt_succ_of_le hj
  rw [w995281 hj']
  erw [MvPolynomial.coeff_X]
  split_ifs with hI
  · subst hI
    have hw : ∀ v : v973332 fun _ : κ => m + 1, Finsupp.weight ω (Finsupp.single v 1) = ω v := by
      intro v
      simp [Finsupp.weight_apply]
    erw [hw, hω]
    simpa using w313712
  · exact zero_mem _

private lemma w054283 {s : WittVector p S}
    (hs : ∀ j ≤ m, s.coeff j ∈ Φ (-(p ^ j * (γ - 2 * j)))) :
    v897839 Φ ω γ (WittVector.map (C : S →+* v129527 S fun _ : κ => m + 1) s) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, MvPolynomial.coeff_C]
  split_ifs with hI
  · subst hI
    simpa using hs j hj
  · exact zero_mem _

end Graded

section w289150
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S ι : Type} [Field K] [CommRing S] [Algebra K S]
  {Φ : ℤ → Submodule K S} {ω : (v973332 fun _ : Option ι => m + 1) → ℤ}

omit [Fact p.Prime] in
private lemma w087983 {A : Type} [CommRing A] (a W η : A) :
    a * W * (1 + η) - a = a * ((W - 1) + ((W - 1) * η + η)) := by ring

private lemma w417993 (hC : v556251 (p := p) Φ ω) (hΦ : Monotone Φ) (w313712 : (1 : S) ∈ Φ 0)
    {Γ w954823 w211621 : ℤ} (hω : ∀ v, ω v = p ^ v.1.2 * (Γ - 2 * v.1.2)) (hΓ : 0 ≤ Γ) (w891441 : w211621 ≤ 0)
    (w518498 : 0 ≤ Γ + w211621) {x : w300491 p ι S} {u₁ : WittVector p S}
    (hx : ∀ l, v897839 Φ ω w954823 (WittVector.map C (x l))) (hu : v897839 Φ ω w211621 (WittVector.map C u₁))
    (e : ι → ℤ) {δ : ℕ} (hδ : δ ≤ 1) (n : ℕ) (l : ι) :
    v897839 Φ ω (w954823 + (Γ + w211621))
      (w811749 p m x u₁ e δ (n + 1) l - WittVector.map C (x l)) := by
  have hη : v897839 Φ ω Γ (w317477 p (fun _ : Option ι => m + 1) S (some l)) := w674806 w313712 hω _
  have hh : v897839 Φ ω (Γ + w211621) ((δ : WittVector p (v129527 S fun _ : Option ι => m + 1)) *
      WittVector.map C u₁ * w317477 p (fun _ : Option ι => m + 1) S none) := by
    obtain rfl | rfl : δ = 0 ∨ δ = 1 := by omega
    · rw [Nat.cast_zero, zero_mul, zero_mul]
      exact w458345 _
    · rw [Nat.cast_one, one_mul, add_comm]
      exact hC.2 _ _ _ _ hu (w674806 w313712 hω _)
  have hW := hh.w286478 hC hΦ w518498 (e l) n
  rw [w811749, w087983]
  exact hC.2 _ _ _ _ (hx l) (hW.add hC ((hW.v593939 hC hΦ hη hΓ).add hC
    (hη.mono hΦ (by linarith))))

end w289150

section Expansion
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S ι : Type} [Field K] [CommRing S] [Algebra K S]

private lemma w442149 (x : w300491 p ι S) (ζ : w300491 p ι (v129527 S fun _ : Option ι => m + 1))
    (Q : w007973 K (m + 1) ι) (J : v174850 fun _ : Option ι => m + 1) :
    (ev K _ (fun l => WittVector.map C (x l) + ζ l) Q).coeff J =
      ∑ I ∈ (shift p m x Q).support,
        (shift p m x Q).coeff I * (ev K _ ζ (monomial I 1)).coeff J := by
  classical
  let φ : (v129527 S fun _ : ι => m + 1) →ₐ[S] v129527 S fun _ : Option ι => m + 1 :=
    aeval fun v => (ζ v.1.1).coeff v.1.2
  let z : w300491 p ι (v129527 S fun _ : ι => m + 1) :=
    w300491.map (C : S →+* v129527 S fun _ : ι => m + 1) x + w317477 p (fun _ : ι => m + 1) S
  have hz : shift p m x Q = ev K _ z Q := rfl
  have hC : ∀ l, WittVector.map φ.toRingHom (WittVector.map C (x l)) =
      WittVector.map C (x l) := by
    intro l
    ext n
    simp [WittVector.map_coeff, φ]
  have w721131 : ∀ v : v973332 fun _ : ι => m + 1,
      (WittVector.map C (x v.1.1) + ζ v.1.1).coeff v.1.2 = φ ((z v.1.1).coeff v.1.2) := by
    intro v
    have hj : v.1.2 < m + 1 := v.2
    have w592256 : WittVector.truncate (m + 1) (WittVector.map φ.toRingHom (z v.1.1)) =
        WittVector.truncate (m + 1) (WittVector.map C (x v.1.1) + ζ v.1.1) := by
      simp only [z, Pi.add_apply, map_add]
      congr 1
      · exact congrArg _ (hC v.1.1)
      · refine TruncatedWittVector.ext fun i => ?_
        rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff,
          w995281 i.2]
        simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        erw [aeval_X]
    have := congrArg (fun y => y.coeff ⟨v.1.2, hj⟩) w592256
    simp only [WittVector.coeff_truncate, WittVector.map_coeff] at this
    exact this.symm
  have hom : (aeval fun v : v973332 (fun _ : ι => m + 1) =>
      (WittVector.map C (x v.1.1) + ζ v.1.1).coeff v.1.2 : w007973 K (m + 1) ι →ₐ[K] _) =
      (φ.restrictScalars K).comp (aeval fun v => (z v.1.1).coeff v.1.2) := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [aeval_X, AlgHom.comp_apply, aeval_X, AlgHom.restrictScalars_apply]
    exact w721131 v
  have key : ev K _ (fun l => WittVector.map C (x l) + ζ l) Q = φ (shift p m x Q) := by
    rw [hz]
    exact congrArg (fun f => f Q) hom
  rw [key]
  conv_lhs => rw [(shift p m x Q).as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [φ, ev, aeval_monomial, map_one, one_mul, MvPolynomial.algebraMap_eq, coeff_C_mul]

end Expansion

section Weights
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
private lemma w907543 {κ : Type} {Γ : ℕ} (hΓ : 2 * m ≤ Γ) (I : v174850 fun _ : κ => m + 1) :
    ((index p m Γ I : ℕ) : ℤ) = Finsupp.weight
      (fun v : v973332 (fun _ : κ => m + 1) => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) I := by
  rw [index, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have w573381 : v.1.2 < m + 1 := v.2
  rw [smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega)]
  push_cast
  ring

omit [Fact p.Prime] in
private lemma v508280 {κ : Type} {γ : ℤ} (hγ : 2 * m ≤ γ) (I : v174850 fun _ : κ => m + 1) :
    0 ≤ Finsupp.weight
      (fun v : v973332 (fun _ : κ => m + 1) => (p : ℤ) ^ v.1.2 * (γ - 2 * v.1.2)) I := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_nonneg fun v _ => ?_
  have w573381 : v.1.2 < m + 1 := v.2
  have h : (0 : ℤ) ≤ γ - 2 * v.1.2 := by omega
  rw [nsmul_eq_mul]
  exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) h)

private lemma w463706 {K S : Type} [Field K] [CommRing S] [Algebra K S] {a : ℤ}
    {X : Submodule K S} {y : S} (h : y ∈ (if a < 0 then ⊥ else X)) (hy : y ≠ 0) :
    0 ≤ a ∧ y ∈ X := by
  split_ifs at h with ha
  · exact absurd ((Submodule.mem_bot K).1 h) hy
  · exact ⟨by omega, h⟩

omit [Fact p.Prime] in
private lemma w481365 {c j : ℕ} (hp : 0 < p) :
    (c : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1) ≤
      (c : ℝ) * ((-((p : ℤ) ^ j * (-1 - 2 * (j : ℤ))) : ℤ) : ℝ) / (p : ℝ) ^ m := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  have key : (c : ℝ) * (-((p : ℝ) ^ j * (-1 - 2 * (j : ℝ)))) * (p : ℝ) ^ (m + 1) -
      (c : ℝ) * (p : ℝ) ^ (j + 1) * (p : ℝ) ^ m = (c : ℝ) * p ^ j * p ^ m * p * (2 * j) := by ring
  have : 0 ≤ (c : ℝ) * p ^ j * p ^ m * p * (2 * j) := by positivity
  linarith

end Weights

theorem w133779 : w894257 := by
  intro w862524 hSub p _ m Γ θ D k c ε N δ K S ι κ η _ _ _ _ _ _ Q e x u' t u u₁ y v w 𝔅 w181343 hu₁ w285542
    J w513829
  classical
  obtain ⟨hΓ, hk, -, -, hδ, -, -, -, ⟨-, a', w110145, ha'⟩, hx, -⟩ := w181343
  have w022260 : u₁ = a' := by
    calc u₁ = u₁ * (u * a') := by rw [w110145, mul_one]
      _ = (u * u₁) * a' := by ring
      _ = a' := by rw [hu₁, one_mul]
  rw [← w022260] at ha'
  have hδ1 : δ ≤ 1 := by rcases hδ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨hmono, w313712, w602226, -, -, -, -, -⟩ := w862524 p K (m + 1) η S w
  have hp : 0 < p := (Fact.out : p.Prime).pos
  set n := (θ + 1) * p ^ m with hn
  let ζ : w300491 p ι (v129527 S fun _ : Option ι => m + 1) := fun l =>
    w811749 p m x u₁ e δ (n + 1) l - WittVector.map C (x l)
  have hP : w504028 p m Q x u₁ e δ (n + 1) =
      ev K _ (fun l => WittVector.map C (x l) + ζ l) Q := by
    have w167635 : w811749 p m x u₁ e δ (n + 1) =
        fun l => WittVector.map C (x l) + ζ l := by
      funext l
      exact (add_sub_cancel _ _).symm
    rw [w504028, w167635]
  rw [hP, w442149]
  refine Submodule.sum_mem _ fun I _ => ?_
  by_cases h0 : (ev K _ ζ (monomial I 1)).coeff J = 0
  · rw [h0, mul_zero]
    exact zero_mem _
  let ω : (v973332 fun _ : Option ι => m + 1) → ℤ := fun v =>
    (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)
  have w843861 : Finsupp.weight ω J = (index p m Γ J : ℤ) := (w907543 (by omega) J).symm
  have hJ' : (index p m Γ J : ℤ) < θ * (p : ℤ) ^ m := by exact_mod_cast w513829
  let Φ₁ : ℤ → Submodule K S := fun a => if a < 0 then ⊥ else ⊤
  have hΦ₁ : Monotone Φ₁ := by
    intro a b hab
    simp only [Φ₁]
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | (exfalso; omega)
  have w125871 : (1 : S) ∈ Φ₁ 0 := by simp [Φ₁]
  have w387587 : ∀ a b, Φ₁ a * Φ₁ b ≤ Φ₁ (a + b) := by
    intro a b
    simp only [Φ₁]
    split_ifs <;> first | (exfalso; omega) | simp
  obtain ⟨w065431, w926752, hsub₁⟩ := hSub p m K S (Option ι) Φ₁ ω hΦ₁ w125871 w387587
  have hC₁ : v556251 (p := p) Φ₁ ω := ⟨w065431, w926752⟩
  have w589020 : ∀ s : WittVector p S, v897839 Φ₁ ω 0 (WittVector.map C s) := fun s =>
    w054283 fun j _ => by
      have h1 := pow_nonneg (Int.natCast_nonneg p) j
      have h2 := Int.natCast_nonneg j
      have hnn : ¬ (-((p : ℤ) ^ j * (0 - 2 * j)) < 0) := by nlinarith
      simp only [Φ₁, hnn, ↓reduceIte]
      exact Submodule.mem_top
  have hζ₁ : ∀ l, v897839 Φ₁ ω Γ (ζ l) := fun l =>
    (w417993 hC₁ hΦ₁ w125871 (fun _ => rfl) (by positivity) le_rfl (by positivity)
      (fun l => w589020 _) (w589020 _) e hδ1 n l).mono hΦ₁ (by simp)
  have hv₁ := hsub₁ ι (fun _ => (Γ : ℤ)) ζ hζ₁ I J
  beta_reduce at hv₁
  obtain ⟨w990717, -⟩ := w463706 hv₁ h0
  have hI := w907543 (p := p) (κ := ι) (by omega : 2 * m ≤ Γ) I
  rw [← hI] at w990717
  have hle : (index p m Γ I : ℤ) < θ * (p : ℤ) ^ m := by linarith
  have w800715 : (shift p m x Q).coeff I ∈ 𝔅 := w285542 I (by exact_mod_cast hle)
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := by positivity
  let Φ₂ : ℤ → Submodule K S := fun a =>
    if a < 0 then ⊥ else w714333 p K (m + 1) w ((c : ℝ) * a / (p : ℝ) ^ m)
  have hΦ₂ : Monotone Φ₂ := by
    intro a b hab
    simp only [Φ₂]
    split_ifs
    · exact le_rfl
    · exact bot_le
    · exfalso; omega
    · exact hmono (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hab) (Nat.cast_nonneg c)) hp0.le)
  have w639040 : (1 : S) ∈ Φ₂ 0 := by simpa [Φ₂] using w313712
  have w090030 : ∀ a b, Φ₂ a * Φ₂ b ≤ Φ₂ (a + b) := by
    intro a b
    by_cases ha : a < 0
    · simp [Φ₂, ha]
    by_cases hb : b < 0
    · simp [Φ₂, hb]
    have hab : ¬ a + b < 0 := by omega
    simp only [Φ₂, ha, hb, hab, ↓reduceIte]
    refine Submodule.mul_le.2 fun y hy z hz => ?_
    have e : (c : ℝ) * ((a + b : ℤ) : ℝ) / (p : ℝ) ^ m = c * a / p ^ m + c * b / p ^ m := by
      push_cast
      ring
    rw [e]
    exact w602226 _ _ y z hy hz
  obtain ⟨w909621, w692295, w831474⟩ := hSub p m K S (Option ι) Φ₂ ω hΦ₂ w639040 w090030
  have hC₂ : v556251 (p := p) Φ₂ ω := ⟨w909621, w692295⟩
  have w501768 : ∀ s : WittVector p S, w130144 p K (m + 1) w c s →
      v897839 Φ₂ ω (-1) (WittVector.map C s) := fun s hs => w054283 fun j hj => by
    have h1 := pow_nonneg (Int.natCast_nonneg p) j
    have h2 := Int.natCast_nonneg j
    have hnn : ¬ (-((p : ℤ) ^ j * (-1 - 2 * j)) < 0) := by nlinarith
    simp only [Φ₂, hnn, ↓reduceIte]
    exact hmono (w481365 hp) (hs j (by omega))
  have hζ₂ : ∀ l, v897839 Φ₂ ω (-1 + ((Γ : ℤ) + -1)) (ζ l) := fun l =>
    w417993 hC₂ hΦ₂ w639040 (fun _ => rfl) (by positivity) (by norm_num) (by omega)
      (fun l => w501768 _ (hx l).1) (w501768 _ ha') e hδ1 n l
  have hv₂ := w831474 ι (fun _ => -1 + ((Γ : ℤ) + -1)) ζ hζ₂ I J
  beta_reduce at hv₂
  obtain ⟨-, w959408⟩ := w463706 hv₂ h0
  have hw₀ := v508280 (p := p) (κ := ι) (γ := -1 + ((Γ : ℤ) + -1)) (by omega) I
  have hA : ((Finsupp.weight ω J - Finsupp.weight (fun v : v973332 (fun _ : ι => m + 1) =>
      (p : ℤ) ^ v.1.2 * (-1 + ((Γ : ℤ) + -1) - 2 * v.1.2)) I : ℤ) : ℝ) ≤ θ * (p : ℝ) ^ m := by
    have : Finsupp.weight ω J - Finsupp.weight (fun v : v973332 (fun _ : ι => m + 1) =>
        (p : ℤ) ^ v.1.2 * (-1 + ((Γ : ℤ) + -1) - 2 * v.1.2)) I ≤ θ * (p : ℤ) ^ m := by linarith
    exact_mod_cast this
  have hθ : c * θ ≤ (c + k + 2) ^ 5 := by
    calc c * θ ≤ (c + k + 2) * (c + k + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ = (c + k + 2) ^ 2 := (sq _).symm
      _ ≤ (c + k + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have w795580 : (c : ℝ) * ((Finsupp.weight ω J - Finsupp.weight (fun v : v973332 (fun _ : ι => m + 1) =>
      (p : ℤ) ^ v.1.2 * (-1 + ((Γ : ℤ) + -1) - 2 * v.1.2)) I : ℤ) : ℝ) / (p : ℝ) ^ m ≤
      (((c + k + 2) ^ 5 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hp0]
    calc (c : ℝ) * _ ≤ c * (θ * (p : ℝ) ^ m) := mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg c)
      _ = ((c * θ : ℕ) : ℝ) * (p : ℝ) ^ m := by push_cast; ring
      _ ≤ (((c + k + 2) ^ 5 : ℕ) : ℝ) * (p : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hθ) hp0.le
  exact Submodule.mul_mem_mul w800715 (hmono w795580 w959408)

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973)
open w439130.w966260.Core (w647678)
open w439130.V.v748001 (w714333 w130144)

lemma w424896.w696899 (w862524 : v748001.w800262) {p : ℕ} [Fact p.Prime] {m c N θ δ : ℕ}
    {K S η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S] (w : η → WittVector p S)
    (u u₁ : WittVector p S) (hu : w130144 p K (m + 1) w c u) (hu₁ : w130144 p K (m + 1) w c u₁)
    (hδ : δ = 0 ∨ δ = 1) :
    ∀ j ≤ θ, u.coeff 0 ^ (N * p ^ m) * ((δ : S) * u₁.coeff 0 ^ p ^ m) ^ j ∈
      w714333 p K (m + 1) w (((N + θ) * c : ℕ) : ℝ) := by
  intro j hj
  obtain ⟨hmono, -, hmul, -⟩ := w862524 p K (m + 1) η S w
  have w641280 := w424896.w201668 w862524 (m + 1) w (w424896.w745283 w862524 m c w hu) N
  have w728815 : (δ : S) ∈ w714333 p K (m + 1) w 0 := by
    have := w424896.w482401 w862524 (K := K) m w δ
    simpa using this
  have hr := hmul _ _ _ _ w728815 (w424896.w745283 w862524 m c w hu₁)
  have hrj := w424896.w201668 w862524 (m + 1) w hr j
  rw [← pow_mul, mul_comm (p ^ m) N] at w641280
  refine hmono ?_ (hmul _ _ _ _ w641280 hrj)
  have : (j : ℝ) ≤ θ := by exact_mod_cast hj
  push_cast
  nlinarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]

theorem w176526 : w598534 := by
  intro w862524 hSub p _ m Γ θ D k c ε N δ K S ι κ η _ _ _ _ _ _ Q e x u' t u u₁ y v w 𝔅 w181343 hu1 w800715
    J w513829
  classical
  obtain ⟨hΓ, hk, -, hT, hδ, ht, hxu, -, w079495, hUx, -⟩ := w181343
  obtain ⟨R, w937202, hR⟩ := hT
  have w617976 : δ = 0 ∨ δ = 1 := by rcases hδ with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have hεδ : ε = 0 ∨ δ = 0 := by
    rcases hδ with ⟨-, h⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  have hu0 : IsUnit (u.coeff 0) := by
    have := congrArg (fun z => WittVector.constantCoeff z) hu1
    simp only [map_mul, map_one, WittVector.constantCoeff_apply] at this
    exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
  have hx : ∀ l, IsUnit ((x l).coeff 0) := fun l => by
    obtain ⟨-, a', ha', -⟩ := hUx l
    have := congrArg (fun z => WittVector.constantCoeff z) ha'
    simp only [map_mul, map_one, WittVector.constantCoeff_apply] at this
    exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
  have hu₁ : w130144 p K (m + 1) w c u₁ := by
    obtain ⟨-, a', ha', w297813⟩ := w079495
    have : a' = u₁ := by
      calc a' = (u₁ * u) * a' := by rw [mul_comm u₁ u, hu1, one_mul]
        _ = u₁ := by rw [mul_assoc, ha', mul_one]
    rwa [← this]
  have hmono := (w862524 p K (m + 1) η S w).1
  set B := (θ + 1) * p ^ m with hB
  set w548221 := w504028 p m Q x u₁ e δ (B + 1) with hKC
  set F : Polynomial ℤ := (1 + Polynomial.X) ^ (N + D * ∑ l, (-e l).toNat) *
    (∑ i ∈ Finset.range (B + 1), (-Polynomial.X) ^ i) ^ (D * ∑ l, (e l).toNat) with w517647
  have hF : F.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, w517647]
    simp [Polynomial.eval_finset_sum, w424896.w627669 (Nat.succ_pos B)]
  have key := w424896.w397113 (θ := θ) (N := N) (D := D) hSub hΓ Q e R hR x u' t u u₁
    hu1 hx hu0 ht hxu hεδ w617976
  have w639332 := w424896.w483777 (Ideal.Quotient.eq.mp key) w513829
  rw [coeff_sub, sub_eq_zero, coeff_C_mul] at w639332
  have hL := w424896.w751239 w862524 (by omega) w 𝔅 (((c + k + 2) ^ 5 : ℕ) : ℝ)
    (((N + θ) * c : ℕ) : ℝ) _ _ F hF w548221 J w513829 w800715
    (w424896.w696899 w862524 w u u₁ w079495.1 hu₁ w617976)
  have hW := w424896.w328881 (b := B) (D := D) (θ := θ) w617976 R w937202 u u' t y J
    (lt_of_le_of_lt (w424896.w369290 hΓ J) w513829)
  rw [w639332] at hL
  have hsplit : u.coeff 0 ^ (N * p ^ m) * w548221.coeff J =
      (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
          (w424896.w903662 p m B δ D R u u' fun l => (t l).coeff 0).coeff J -
        ((∏ l, (x l).coeff 0 ^ (D * p ^ m)) *
          (w424896.w903662 p m B δ D R u u' fun l => (t l).coeff 0).coeff J - u.coeff
              0 ^ (N * p ^ m) * w548221.coeff J) := by
    rw [Finset.prod_pow]; ring
  rw [hsplit]
  refine Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mul_mem_mul
    (Submodule.mem_span_singleton_self _) ((w862524 p K (m + 1) _ S _).1 ?_ hW)))
        (Submodule.mem_sup_right
      (mul_le_mul' le_rfl (hmono ?_) hL))
  · have h4 : 2 ^ 4 ≤ (k + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have h2 : 2 * (k + 2) ≤ (k + 2) ^ 5 := by rw [pow_succ]; nlinarith
    exact_mod_cast (show k + θ + 1 ≤ (k + 2) ^ 5 by omega)
  · have h1 : k ≤ (c + k + 2) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (c + k + 2))
    have h2 : (N + θ) * c ≤ (c + k + 2) ^ 5 * (c + k + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : (c + k + 2) ^ 5 + (N + θ) * c ≤ (c + k + 2) ^ 6 := by
      rw [show (c + k + 2) ^ 6 = (c + k + 2) ^ 5 * (c + k + 1) + (c + k + 2) ^ 5 by ring]; omega
    exact_mod_cast h3

end w439130.w078010

end

namespace w439130.w078010

theorem w816879 : w929736 := fun span sub lin =>
  w841717 span
    (w518863 span lin (w290704 sub)
        (w578079 span sub (w951969 span sub)))
    (w133779 span sub) (w176526 span sub)

end w439130.w078010
