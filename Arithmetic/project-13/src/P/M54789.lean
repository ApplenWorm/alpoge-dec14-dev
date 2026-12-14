import P.M72512
import P.M62833

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973)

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
  {a : WittVector p (v129527 S fun _ : κ => m + 1)}

private lemma w458345 (γ : ℤ) : v897839 (p := p) Φ ω γ 0 := fun j _ I => by
  simp [WittVector.zero_coeff]

omit [Fact p.Prime] in
private lemma v897839.mono (hΦ : Monotone Φ) (ha : v897839 Φ ω γ a) (h : γ' ≤ γ) :
    v897839 Φ ω γ' a := fun j hj I =>
  hΦ (sub_le_sub_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) _) (ha j hj I)

omit [Fact p.Prime] in
private lemma v897839.congr (ha : v897839 Φ ω γ a) (h : γ = γ') : v897839 Φ ω γ' a := h ▸ ha

private lemma v897839.pow (hC : v556251 (p := p) Φ ω)
    (h1 : v897839 Φ ω 0 (1 : WittVector p (v129527 S fun _ : κ => m + 1))) (ha : v897839 Φ ω γ a) :
    ∀ i : ℕ, v897839 Φ ω ((i : ℤ) * γ) (a ^ i)
  | 0 => by
    rw [pow_zero]
    exact h1.congr (by simp)
  | i + 1 => by
    rw [pow_succ]
    exact (hC.2 _ _ _ _ (v897839.pow hC h1 ha i) ha).congr (by push_cast; ring)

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

private lemma w463706 {K S : Type} [Field K] [CommRing S] [Algebra K S] {a : ℤ}
    {X : Submodule K S} {y : S} (h : y ∈ (if a < 0 then ⊥ else X)) (hy : y ≠ 0) :
    0 ≤ a ∧ y ∈ X := by
  split_ifs at h with ha
  · exact absurd ((Submodule.mem_bot K).1 h) hy
  · exact ⟨by omega, h⟩

private def w217073 (p : ℕ) [Fact p.Prime] (m Γ n : ℕ) (κ S : Type) [CommRing S] :
    Ideal (v129527 S fun _ : κ => m + 1) where
  carrier := {P | ∀ a ∈ P.support, n ≤ index p m Γ a}
  zero_mem' := by simp
  add_mem' := by
    classical
    intro P Q hP hQ a ha
    rcases Finset.mem_union.1 (support_add ha) with h | h
    · exact hP a h
    · exact hQ a h
  smul_mem' := by
    classical
    intro c P hP a ha
    rw [smul_eq_mul] at ha
    obtain ⟨b, -, a', ha', rfl⟩ := Finset.mem_add.1 (support_mul c P ha)
    exact (hP a' ha').trans (by unfold index; rw [map_add]; exact Nat.le_add_left _ _)

end Weights

section Reduction
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]

private def v040221 (m : ℕ) (I₀ : Ideal A) :
    WittVector p A →+* TruncatedWittVector p (m + 1) (A ⧸ I₀) :=
  (WittVector.truncate (m + 1)).comp (WittVector.map (Ideal.Quotient.mk I₀))

private lemma w511416 (m : ℕ) (I₀ : Ideal A) {a b : WittVector p A} :
    v040221 m I₀ a = v040221 m I₀ b ↔ ∀ j < m + 1, a.coeff j - b.coeff j ∈ I₀ := by
  constructor
  · intro h j hj
    have := congrArg (fun y => y.coeff ⟨j, hj⟩) h
    simp only [v040221, RingHom.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff] at this
    exact Ideal.Quotient.eq.1 this
  · intro h
    refine TruncatedWittVector.ext fun i => ?_
    simp only [v040221, RingHom.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff]
    exact Ideal.Quotient.eq.2 (h i i.2)

private lemma w691373 {B : Type} [CommRing B] (f : WittVector p A →+* B)
    (h : WittVector p A) (e : ℤ) (n : ℕ) :
    f (w700826 p h e n) =
      (1 + f h) ^ e.toNat * (∑ i ∈ Finset.range n, (-f h) ^ i) ^ (-e).toNat := by
  simp [w700826, map_mul, map_pow, map_add, map_one, map_sum, map_neg]

private lemma w057374 (h : WittVector p A) (e : ℤ) (n : ℕ) :
    w700826 p h e n * w700826 p h (-e) n =
      (1 - (-h) ^ n) ^ (e.toNat + (-e).toNat) := by
  have hg : (1 + h) * ∑ i ∈ Finset.range n, (-h) ^ i = 1 - (-h) ^ n := by
    rw [← mul_neg_geom_sum, sub_neg_eq_add]
  rw [w700826, w700826, neg_neg, ← hg]
  generalize ∑ i ∈ Finset.range n, (-h) ^ i = g
  rw [mul_pow, pow_add, pow_add]
  ring

end Reduction

section Evaluation
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S ι κ : Type} [Field K] [CommRing S] [Algebra K S]

private lemma w768306 (I₀ : Ideal (v129527 S fun _ : κ => m + 1))
    (z z' : w300491 p ι (v129527 S fun _ : κ => m + 1)) (Q : w007973 K (m + 1) ι)
    (h : ∀ l, v040221 m I₀ (z l) = v040221 m I₀ (z' l)) : ev K _ z Q - ev K _ z' Q ∈ I₀ := by
  rw [← Ideal.Quotient.eq]
  have key : ∀ y : w300491 p ι (v129527 S fun _ : κ => m + 1), Ideal.Quotient.mk I₀ (ev K _ y Q) =
      aeval (fun v : v973332 (fun _ : ι => m + 1) =>
        Ideal.Quotient.mkₐ K I₀ ((y v.1.1).coeff v.1.2)) Q := by
    intro y
    rw [← Ideal.Quotient.mkₐ_eq_mk K]
    exact MvPolynomial.comp_aeval_apply (R := K)
      (f := fun v : v973332 (fun _ : ι => m + 1) => (y v.1.1).coeff v.1.2) (Ideal.Quotient.mkₐ K I₀) Q
  rw [key, key]
  refine congrArg (fun f => aeval f Q) (funext fun v => ?_)
  rw [Ideal.Quotient.mkₐ_eq_mk]
  exact Ideal.Quotient.eq.2 ((w511416 m I₀).1 (h v.1.1) v.1.2 v.2)

private lemma w968919 (φ : (v129527 S fun _ : κ => m + 1) →ₐ[S] v129527 S fun _ : κ => m + 1)
    (z : w300491 p ι (v129527 S fun _ : κ => m + 1)) (Q : w007973 K (m + 1) ι) :
    φ (ev K _ z Q) = ev K _ (fun l => WittVector.map φ.toRingHom (z l)) Q := by
  change (φ.restrictScalars K) (aeval (fun v : v973332 (fun _ : ι => m + 1) =>
      (z v.1.1).coeff v.1.2) Q) = aeval (fun v : v973332 (fun _ : ι => m + 1) =>
      (WittVector.map φ.toRingHom (z v.1.1)).coeff v.1.2) Q
  rw [MvPolynomial.comp_aeval_apply]
  refine congrArg (fun f => aeval f Q) (funext fun v => ?_)
  rw [WittVector.map_coeff]
  rfl

end Evaluation

theorem w290704 : w924676 := by
  intro hSub p _ m Γ δ n K S ι _ _ _ _ _ _ Q e x u₁ I hΓ hI
  classical
  have hn : 1 ≤ n := by omega
  let Y := w317477 p (fun _ : Option ι => m + 1) S
  let h : WittVector p (v129527 S fun _ : Option ι => m + 1) :=
    (δ : WittVector p _) * WittVector.map C u₁ * Y none
  let η := w192397 p m u₁ e δ n
  let φ : (v129527 S fun _ : Option ι => m + 1) →ₐ[S] v129527 S fun _ : Option ι => m + 1 :=
    aeval fun v => (η v.1.1).coeff v.1.2
  let A' : w300491 p ι (v129527 S fun _ : Option ι => m + 1) := fun l =>
    WittVector.map C (x l) * (1 + Y (some l) + (e l : WittVector p _) * h)
  have hA : ∀ l, WittVector.map C (x l) + ∑ o, WittVector.map C (w611353 p x u₁ e δ l o) *
      w317477 p (fun _ : Option ι => m + 1) S o = A' l := by
    intro l
    rw [Fintype.sum_option]
    have hs : ∀ l' : ι, WittVector.map (C : S →+* v129527 S fun _ : Option ι => m + 1)
        (w611353 p x u₁ e δ l (some l')) * Y (some l') =
        if l = l' then WittVector.map C (x l) * Y (some l) else 0 := by
      intro l'
      by_cases hl : l = l'
      · subst hl
        simp [w611353]
      · simp [w611353, hl]
    simp only [Y] at hs
    rw [Finset.sum_congr rfl fun l' _ => hs l', Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    simp only [A', h, Y, w611353, Option.elim, map_mul, map_natCast, map_intCast]
    ring
  have w789970 : w578634 p m x (w611353 p x u₁ e δ) Q = ev K _ A' Q :=
    congrArg (fun z : w300491 p ι (v129527 S fun _ : Option ι => m + 1) => ev K _ z Q) (funext hA)
  have h1 : ∑ J ∈ (w504028 p m Q x u₁ e δ n).support,
      (w504028 p m Q x u₁ e δ n).coeff J *
        (ev K _ (w192397 p m u₁ e δ n) (monomial J 1)).coeff I =
      (φ (w504028 p m Q x u₁ e δ n)).coeff I := by
    conv_rhs => rw [(w504028 p m Q x u₁ e δ n).as_sum]
    rw [map_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp only [φ, η, ev, aeval_monomial, map_one, one_mul, MvPolynomial.algebraMap_eq, coeff_C_mul]
  have h2 : φ (w504028 p m Q x u₁ e δ n) = ev K _ (fun l =>
      WittVector.map φ.toRingHom (w811749 p m x u₁ e δ n l)) Q := w968919 φ _ Q
  rw [h1, w789970, h2]
  let w883053 := w217073 p m Γ n (Option ι) S
  let ψ := v040221 (p := p) m w883053
  let ψ' := ψ.comp (WittVector.map φ.toRingHom)
  have w903810 : ∀ s : WittVector p S, WittVector.map φ.toRingHom (WittVector.map C s) =
      WittVector.map C s := by
    intro s
    ext j
    simp [WittVector.map_coeff, φ]
  have w846013 : ∀ o, ψ' (Y o) = ψ (η o) := by
    intro o
    refine (w511416 m w883053).2 fun j hj => ?_
    rw [WittVector.map_coeff, w995281 hj]
    simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    erw [aeval_X]
    rw [sub_self]
    exact zero_mem _
  have hh : ψ' h = ψ h := by
    have e1 : ψ' h = ψ (δ : WittVector p _) * ψ (WittVector.map C u₁) * ψ' (Y none) := by
      simp only [ψ', h, RingHom.comp_apply, map_mul, map_natCast, w903810]
    rw [e1, w846013]
    simp only [h, map_mul]
    rfl
  let M' : w300491 p ι (v129527 S fun _ : Option ι => m + 1) := fun l =>
    WittVector.map C (x l) * w700826 p h (e l) n * (1 + η (some l))
  have hP : ∀ l, ψ' (w811749 p m x u₁ e δ n l) = ψ (M' l) := by
    intro l
    have hx : ψ' (WittVector.map C (x l)) = ψ (WittVector.map C (x l)) := by
      simp only [ψ', RingHom.comp_apply, w903810]
    change ψ' (WittVector.map C (x l) * w700826 p h (e l) n * (1 + Y (some l))) = _
    rw [map_mul, map_mul, map_add, map_one, hx, w691373, hh, w846013]
    simp only [M', h, map_mul, map_add, map_one, w691373, map_natCast]
  have hη : ∀ l, 1 + η (some l) =
      (1 + Y (some l) + (e l : WittVector p _) * h) * w700826 p h (-e l) n := by
    intro l
    change 1 + ((1 + Y (some l) + (e l : WittVector p _) * h) * w700826 p h (-e l) n - 1) = _
    ring
  let c : ι → WittVector p (v129527 S fun _ : Option ι => m + 1) := fun l =>
    (∑ i ∈ Finset.range ((e l).toNat + (-e l).toNat), (1 - (-h) ^ n) ^ i) * (-(-1) ^ n)
  have hM : ∀ l, M' l = A' l + A' l * (h ^ n * c l) := by
    intro l
    have w728137 := w057374 h (e l) n
    have w969259 := geom_sum_mul (1 - (-h) ^ n) ((e l).toNat + (-e l).toNat)
    have hneg : (-h) ^ n = (-1) ^ n * h ^ n := neg_pow h n
    simp only [M', A', c]
    rw [hη]
    have hB : ∃ B, B = WittVector.map C (x l) * (1 + Y (some l) +
        ((e l : ℤ) : WittVector p (v129527 S fun _ : Option ι => m + 1)) * h) := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ := hB
    rw [← hB]
    have hB' : WittVector.map C (x l) * w700826 p h (e l) n * ((1 + Y (some l) +
        ((e l : ℤ) : WittVector p (v129527 S fun _ : Option ι => m + 1)) * h) *
          w700826 p h (-e l) n) =
              B * (w700826 p h (e l) n * w700826 p h (-e l) n) := by
      rw [hB]; ring
    rw [hB']
    linear_combination B * w728137 - B * w969259 -
      B * (∑ i ∈ Finset.range ((e l).toNat + (-e l).toNat), (1 - (-h) ^ n) ^ i) * hneg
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
  let ω : (v973332 fun _ : Option ι => m + 1) → ℤ := fun v => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)
  obtain ⟨w065431, w926752, -⟩ := hSub p m K S (Option ι) Φ₁ ω hΦ₁ w125871 w387587
  have hC₁ : v556251 (p := p) Φ₁ ω := ⟨w065431, w926752⟩
  have hconst : ∀ s : WittVector p S, v897839 Φ₁ ω 0 (WittVector.map C s) := fun s =>
    w054283 fun j _ => by
      have h1 := pow_nonneg (Int.natCast_nonneg p) j
      have h2 := Int.natCast_nonneg j
      have hnn : ¬ (-((p : ℤ) ^ j * (0 - 2 * j)) < 0) := by nlinarith
      simp only [Φ₁, hnn, ↓reduceIte]
      exact Submodule.mem_top
  have w313712 : v897839 Φ₁ ω 0 (1 : WittVector p (v129527 S fun _ : Option ι => m + 1)) := by
    have := hconst 1
    rwa [map_one] at this
  let w669257 : Subring (WittVector p (v129527 S fun _ : Option ι => m + 1)) :=
    { carrier := {a | v897839 Φ₁ ω 0 a}
      zero_mem' := w458345 0
      one_mem' := w313712
      add_mem' := fun ha hb => (hC₁.1 0 _ _ ha hb).1
      neg_mem' := fun ha => (hC₁.1 0 _ _ ha ha).2
      mul_mem' := fun ha hb => (hC₁.2 0 0 _ _ ha hb).congr (add_zero 0) }
  have w782111 : (0 : ℤ) ≤ Γ := Int.natCast_nonneg Γ
  have w380445 : ∀ o, v897839 Φ₁ ω Γ (Y o) := fun o => w674806 w125871 (fun _ => rfl) o
  have w597482 : ∀ o, Y o ∈ w669257 := fun o => (w380445 o).mono hΦ₁ w782111
  have w522544 : (δ : WittVector p (v129527 S fun _ : Option ι => m + 1)) ∈ w669257 := by
    have := hconst (δ : WittVector p S)
    rwa [map_natCast] at this
  have w745119 : v897839 Φ₁ ω Γ h :=
    (hC₁.2 _ _ _ _ (hC₁.2 _ _ _ _ w522544 (hconst u₁)) (w380445 none)).congr (by ring)
  have w767044 : h ∈ w669257 := w745119.mono hΦ₁ w782111
  have w671926 : ∀ l, A' l ∈ w669257 := by
    intro l
    have he : ((e l : ℤ) : WittVector p (v129527 S fun _ : Option ι => m + 1)) ∈ w669257 := by
      have := hconst ((e l : ℤ) : WittVector p S)
      rwa [map_intCast] at this
    exact w669257.mul_mem (hconst _) (w669257.add_mem (w669257.add_mem w669257.one_mem (w597482 _)) (w669257.mul_mem he w767044))
  have hc0 : ∀ l, c l ∈ w669257 := fun l =>
    w669257.mul_mem (w669257.sum_mem fun i _ => w669257.pow_mem (w669257.sub_mem w669257.one_mem
      (w669257.pow_mem (w669257.neg_mem w767044) n)) i) (w669257.neg_mem (w669257.pow_mem (w669257.neg_mem w669257.one_mem) n))
  have hE : ∀ l, ∀ j < m + 1, (A' l * (h ^ n * c l)).coeff j ∈ w883053 := by
    intro l j hj a ha
    have hg : v897839 Φ₁ ω (0 + ((n : ℤ) * Γ + 0)) (A' l * (h ^ n * c l)) :=
      hC₁.2 _ _ _ _ (w671926 l) (hC₁.2 _ _ _ _ (v897839.pow hC₁ w313712 w745119 n) (hc0 l))
    have hmem := hg j (by omega) a
    obtain ⟨hnn, -⟩ := w463706 hmem (Finsupp.mem_support_iff.1 ha)
    have hidx := w907543 (p := p) (κ := Option ι) (by omega : 2 * m ≤ Γ) a
    have hpj : (1 : ℤ) ≤ (p : ℤ) ^ j :=
      one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    have hjm : (j : ℤ) ≤ m := by omega
    have w618960 : (n : ℤ) * (2 * m + 2) ≤ n * Γ := by
      have := Nat.mul_le_mul_left n hΓ
      exact_mod_cast this
    have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
    have hmn : (m : ℤ) ≤ m * n := by nlinarith
    have hX : (n : ℤ) ≤ n * Γ - 2 * j := by linarith
    have w982313 : (n : ℤ) * Γ - 2 * j ≤ (p : ℤ) ^ j * (n * Γ - 2 * j) := by
      nlinarith [mul_le_mul_of_nonneg_right hpj (by linarith : (0 : ℤ) ≤ n * Γ - 2 * j)]
    have hfin : (n : ℤ) ≤ index p m Γ a := by
      rw [hidx]
      have : Finsupp.weight ω a - (p : ℤ) ^ j * (0 + ((n : ℤ) * Γ + 0) - 2 * j) ≥ 0 := hnn
      simp only [zero_add, add_zero] at this
      linarith
    exact_mod_cast hfin
  have w418967 : ∀ l, ψ (A' l) = ψ' (w811749 p m x u₁ e δ n l) := by
    intro l
    have h0 : ψ (A' l * (h ^ n * c l)) = ψ 0 :=
      (w511416 m w883053).2 fun j hj => by simpa [WittVector.zero_coeff] using hE l j hj
    rw [hP, hM, map_add, h0, map_zero, add_zero]
  have hd := w768306 w883053 A' (fun l => WittVector.map φ.toRingHom
    (w811749 p m x u₁ e δ n l)) Q w418967
  by_contra w713276
  have hs : I ∈ (ev K _ A' Q - ev K _ (fun l => WittVector.map φ.toRingHom
      (w811749 p m x u₁ e δ n l)) Q).support := by
    rw [MvPolynomial.mem_support_iff, coeff_sub]
    exact sub_ne_zero.2 w713276
  have := hd I hs
  omega

end w439130.w078010
