import Mathlib
import P.M62595
import P.M23129
import P.M29849
import P.M11879
import P.M71195
import P.M40863
import P.M27417
import P.M09605
import P.M45035
import P.M93610
import P.M09520
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692.Z.w968616

open MvPolynomial

noncomputable section

theorem w513606 {z : ℂ} (h : 0 < z.im) : w211692.w478872 z = w099071.w478872 z := by
  rw [w211692.w478872, dif_pos h, w099071.J.w451247.w772237 (show z ∈ w099071.v017302 from h)]

theorem w315060 (w233372 : w211692.Z.w835537) {z : w211692.Z.w091487 → ℂ} (w338755 : z ∈ w211692.Z.w964983)
    (hnc : ∃ s s' : w211692.Z.w091487, z s ≠ z s') {C : Set ℂ} (hC : C.Countable) :
    {s : w211692.Z.w091487 | z s ∈ C}.Countable := by
  have e : {s : w211692.Z.w091487 | z s ∈ C} =
      ⋃ c ∈ C, {s : w211692.Z.w091487 | (z - algebraMap ℂ (w211692.Z.w091487 → ℂ) c) s = 0} := by
    ext s; simp [sub_eq_zero]
  rw [e]
  refine hC.biUnion fun c _ => w233372 _ ?_ ?_
  · exact w211692.Z.w964983.sub_mem w338755 (w211692.Z.w964983.algebraMap_mem c)
  · intro h0
    obtain ⟨s, s', hss⟩ := hnc
    apply hss
    have h1 := congrFun h0 s
    have h2 := congrFun h0 s'
    simp [sub_eq_zero] at h1 h2
    rw [h1, h2]

theorem w283856 (a : ℂ) : {u : ℂ | u ∈ w099071.v017302 ∧ w099071.w478872 u = a}.Countable := by
  have := w099071.C.w575666.w825903
  rcases Set.eq_empty_or_nonempty {u : ℂ | u ∈ w099071.v017302 ∧ w099071.w478872 u = a} with h | ⟨u0, hu0, w110581⟩
  · rw [h]; exact Set.countable_empty
  · refine (Set.countable_range (fun γ : Matrix.SpecialLinearGroup (Fin 2) ℤ =>
      ((γ • (⟨u0, hu0⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ))).mono ?_
    rintro u ⟨hu, w844594⟩
    obtain ⟨γ, hγ⟩ := w099071.J.w851056 ⟨u0, hu0⟩ ⟨u, hu⟩
      (by rw [← w099071.J.w451247.w772237 hu0, ← w099071.J.w451247.w772237 hu, w110581, w844594])
    exact ⟨γ, (congrArg (fun τ : UpperHalfPlane => (τ : ℂ)) hγ).symm⟩

theorem w120842 (w233372 : w211692.Z.w835537) {z : w211692.Z.w091487 → ℂ} (w338755 : z ∈ w211692.Z.w964983)
    (hz : ∀ s, 0 < (z s).im) (hnc : ∃ s s' : w211692.Z.w091487, z s ≠ z s') {B : Set ℂ}
    (hB : B.Countable) : {s : w211692.Z.w091487 | w099071.w478872 (z s) ∈ B}.Countable := by
  refine (w315060 w233372 w338755 hnc (hB.biUnion fun a _ => w283856 a)).mono ?_
  intro s hs
  simp only [Set.mem_setOf_eq, Set.mem_iUnion]
  exact ⟨_, hs, hz s, rfl⟩

theorem w365402 : ¬ (Set.univ : Set w211692.Z.w091487).Countable := by
  intro h
  have h1 : Countable w211692.Z.w091487 := Set.countable_univ_iff.mp h
  have h2 := Cardinal.mk_Ioo_real (show (0 : ℝ) < 1 by norm_num)
  have h3 : Cardinal.mk w211692.Z.w091487 ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  rw [h2] at h3
  exact absurd h3 (not_le.mpr Cardinal.aleph0_lt_continuum)

theorem w913018 {α ι : Type} {A : Set α} (hA : ¬ A.Countable) {I : Set ι} (hI : I.Countable)
    (B : ι → Set α) (hsub : A ⊆ ⋃ i ∈ I, B i) : ∃ i ∈ I, ¬ (B i).Countable := by
  by_contra h
  push Not at h
  exact hA ((hI.biUnion h).mono hsub)

theorem w781307 {n : ℕ} (P : MvPolynomial (Fin n) ℂ) {f : ℂ → Fin n → ℂ} {u : ℂ}
    (hf : ∀ k, DifferentiableAt ℂ (fun v => f v k) u) :
    DifferentiableAt ℂ (fun v => MvPolynomial.eval (f v) P) u := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p k hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (hf k)

theorem w766280 : w099071.v017302.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((n : ℂ) + 1) * Complex.I) ?_ ?_
  · intro a b h
    have h' := congrArg Complex.im h
    simp at h'
    exact_mod_cast h'
  · intro n
    show 0 < (((n : ℂ) + 1) * Complex.I).im
    simp
    positivity

end

end w211692.Z.w968616

namespace w211692.Z.w968616

open MvPolynomial

noncomputable section

theorem w256120 {n : ℕ} (x : Fin n → ℂ) (F : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.aeval x F = MvPolynomial.eval x F := by
  rw [MvPolynomial.aeval_def, Algebra.algebraMap_self]
  rfl

theorem w301801 (f : MvPolynomial (Fin 2) ℂ) (hf : f ≠ 0) :
    ringKrullDim (MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {f}) ≤ 1 := by
  have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hf)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field] at h1
  simp only [Nat.card_eq_fintype_card, ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_ofNat,
    zero_add] at h1
  generalize ringKrullDim (MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {f}) = d at h1 ⊢
  induction d using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe e =>
    induction e using ENat.recTopCoe with
    | top =>
      exfalso
      have h5 : (((⊤ : ℕ∞) + 1 : ℕ∞) : WithBot ℕ∞) ≤ ((2 : ℕ∞) : WithBot ℕ∞) := h1
      have w911673 := WithBot.coe_le_coe.mp h5
      simp at w911673
    | coe n =>
      have h5 : (((n : ℕ∞) + 1 : ℕ∞) : WithBot ℕ∞) ≤ ((2 : ℕ∞) : WithBot ℕ∞) := h1
      have w911673 := WithBot.coe_le_coe.mp h5
      have h3 : n + 1 ≤ 2 := by exact_mod_cast w911673
      have h4 : n ≤ 1 := by omega
      show (((n : ℕ∞)) : WithBot ℕ∞) ≤ ((1 : ℕ∞) : WithBot ℕ∞)
      exact WithBot.coe_le_coe.mpr (by exact_mod_cast h4)

theorem w548202 (f : MvPolynomial (Fin 2) ℂ) (hf : Prime f) :
    ∃ C : w099071.w569116 2, (∀ x, x ∈ C.V ↔ MvPolynomial.eval x f = 0) ∧
      ∀ k : Fin 2, k ∈ C.S ↔ ∀ a : ℂ, MvPolynomial.X k - MvPolynomial.C a ∉ Ideal.span {f} := by
  have hp : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  obtain ⟨C, hV, hS, -⟩ := w099071.E.w520021 ℂ 2 (Ideal.span {f}) hp (w301801 f hf.ne_zero)
  refine ⟨C, fun x => ?_, hS⟩
  rw [w099071.w569116.V] at *
  rw [hV]
  constructor
  · intro hx
    have := hx f (Ideal.subset_span rfl)
    rwa [w256120] at this
  · intro hx F hF
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hF
    rw [w256120, map_mul, hx, mul_zero]

theorem w188078 (G : MvPolynomial (Fin 2) ℂ) (hG : G ≠ 0) (v : w211692.Z.w091487 → Fin 2 → ℂ)
    (w137131 : ∀ s, MvPolynomial.eval (v s) G = 0) :
    ∃ f : MvPolynomial (Fin 2) ℂ, Prime f ∧ ¬ {s | MvPolynomial.eval (v s) f = 0}.Countable := by
  classical
  obtain ⟨fs, w596599, u, hu⟩ := UniqueFactorizationMonoid.exists_prime_factors G hG
  have hsub : (Set.univ : Set w211692.Z.w091487) ⊆ ⋃ f ∈ (fs.toFinset :
      Set (MvPolynomial (Fin 2) ℂ)), {s | MvPolynomial.eval (v s) f = 0} := by
    intro s _
    have h0 : MvPolynomial.eval (v s) (fs.prod * ↑u) = 0 := by
      rw [hu]; exact w137131 s
    rw [map_mul, map_multiset_prod] at h0
    have hu0 : MvPolynomial.eval (v s) (↑u : MvPolynomial (Fin 2) ℂ) ≠ 0 :=
      (u.isUnit.map (MvPolynomial.eval (v s))).ne_zero
    have h1 := (mul_eq_zero.mp h0).resolve_right hu0
    obtain ⟨a, ha, ha0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h1)
    simp only [Set.mem_iUnion]
    exact ⟨a, by simpa using ha, ha0⟩
  obtain ⟨f, hf, hfc⟩ := w913018 w365402 (Finset.countable_toSet _) _ hsub
  exact ⟨f, w596599 f (by simpa using hf), hfc⟩

def w523638 (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (k : Fin 2) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C ((γ k 0 0 : ℤ) : ℂ) * MvPolynomial.X k + MvPolynomial.C ((γ k 0 1 : ℤ) : ℂ)

def w051885 (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (k : Fin 2) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C ((γ k 1 0 : ℤ) : ℂ) * MvPolynomial.X k + MvPolynomial.C ((γ k 1 1 : ℤ) : ℂ)

def w587598 (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (H : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial (Fin 2) ℂ :=
  ∑ m ∈ H.support, MvPolynomial.C (H.coeff m) *
    ∏ k, (w523638 γ k ^ m k * w051885 γ k ^ (H.degreeOf k - m k))

theorem w907742 (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (H : MvPolynomial (Fin 2) ℂ)
    (v : Fin 2 → ℂ) (w573381 : ∀ k, v k ∈ w099071.v017302) :
    MvPolynomial.eval v (w587598 γ H) =
      (∏ k, (((γ k 1 0 : ℤ) : ℂ) * v k + ((γ k 1 1 : ℤ) : ℂ)) ^ H.degreeOf k) *
        MvPolynomial.eval (w099071.v089970 γ v) H := by
  rw [MvPolynomial.eval_eq' (w099071.v089970 γ v) H, Finset.mul_sum]
  simp only [w587598, w523638, w051885, map_sum, map_mul, map_prod, map_pow, map_add, MvPolynomial.eval_C,
    MvPolynomial.eval_X]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  have hle : m k ≤ H.degreeOf k := MvPolynomial.monomial_le_degreeOf k hm
  have hd := w099071.I.w498153.w330723 (γ k) (w573381 k)
  have hd' : v k * ((γ k 1 0 : ℤ) : ℂ) + ((γ k 1 1 : ℤ) : ℂ) ≠ 0 := by rwa [mul_comm] at hd
  simp only [w099071.v089970, w099071.w091073]
  rw [div_pow]
  conv_rhs => rw [← Nat.sub_add_cancel hle, pow_add]
  field_simp

theorem w457540 (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) {t : ℂ} (ht : t ∈ w099071.v017302) :
    w099071.w091073 γ (w099071.w091073 γ⁻¹ t) = t := by
  have h1 := w099071.I.w523531 γ⁻¹ ⟨t, ht⟩
  have h2 := w099071.I.w523531 γ (γ⁻¹ • (⟨t, ht⟩ : UpperHalfPlane))
  rw [h1, h2, smul_inv_smul]

theorem w779239 (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (H : MvPolynomial (Fin 2) ℂ)
    (hH : H ≠ 0) : w587598 γ H ≠ 0 := by
  intro hQ
  apply hH
  refine MvPolynomial.funext_set (fun _ => w099071.v017302) (fun _ => w766280) fun t ht => ?_
  have ht' : ∀ k, t k ∈ w099071.v017302 := fun k => ht k (Set.mem_univ k)
  let v : Fin 2 → ℂ := fun k => w099071.w091073 (γ k)⁻¹ (t k)
  have w573381 : ∀ k, v k ∈ w099071.v017302 := fun k => w099071.I.w498153.w027130 _ (ht' k)
  have hact : w099071.v089970 γ v = t := funext fun k => w457540 (γ k) (ht' k)
  have e := w907742 γ H v w573381
  rw [hQ, map_zero, hact] at e
  have w728137 : (∏ k, (((γ k 1 0 : ℤ) : ℂ) * v k + ((γ k 1 1 : ℤ) : ℂ)) ^ H.degreeOf k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (w099071.I.w498153.w330723 (γ k) (w573381 k))
  rw [map_zero]
  exact ((mul_eq_zero.mp e.symm).resolve_left w728137)

end

end w211692.Z.w968616

namespace w211692.Z.w968616

open MvPolynomial

noncomputable section

abbrev v773960 : Type := Matrix (Fin 2) (Fin 2) ℤ

theorem w099017 : IsOpen w099071.v017302 := isOpen_lt continuous_const Complex.continuous_im

theorem w590132 {a b : ℂ} (ha : a ∈ w099071.v017302) (hb : b ∈ w099071.v017302) (h : w099071.w478872 a = w099071.w478872 b) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℤ, a = w099071.w091073 g b := by
  obtain ⟨γ, hγ⟩ := w099071.J.w851056 ⟨b, hb⟩ ⟨a, ha⟩
    (by rw [← w099071.J.w451247.w772237 hb, ← w099071.J.w451247.w772237 ha, h])
  refine ⟨γ, ?_⟩
  rw [w099071.I.w523531 γ ⟨b, hb⟩, ← hγ]

theorem w286953 (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) {a : ℂ} (ha : a ∈ w099071.v017302) :
    w099071.w626052 (γ : v773960) a (w099071.w091073 γ a) := by
  have := w099071.J.w451247.w160003 γ ⟨a, ha⟩
  rwa [← w099071.I.w523531] at this

theorem w687504 (w233372 : w211692.Z.w835537) {z w : w211692.Z.w091487 → ℂ} (w338755 : z ∈ w211692.Z.w964983)
    (w056385 : w ∈ w211692.Z.w964983) (hz : ∀ s, 0 < (z s).im) (hw : ∀ s, 0 < (w s).im)
    (w040373 : ∃ s s' : w211692.Z.w091487, z s ≠ z s') (w755380 : ∃ s s' : w211692.Z.w091487, w s ≠ w s')
    (f : MvPolynomial (Fin 2) ℂ)
    (hA : ¬ {s | MvPolynomial.eval ![w099071.w478872 (z s), w099071.w478872 (w s)] f = 0}.Countable) (k : Fin 2)
    (a : ℂ) : MvPolynomial.X k - MvPolynomial.C a ∉ Ideal.span {f} := by
  intro hmem
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp hmem
  apply hA
  have key : ∀ s, MvPolynomial.eval ![w099071.w478872 (z s), w099071.w478872 (w s)] f = 0 →
      ![w099071.w478872 (z s), w099071.w478872 (w s)] k = a := by
    intro s hs
    have e : MvPolynomial.eval ![w099071.w478872 (z s), w099071.w478872 (w s)] (MvPolynomial.X k - MvPolynomial.C a) = 0 := by
      rw [← hg, map_mul, hs, mul_zero]
    simpa [sub_eq_zero] using e
  fin_cases k
  · refine (w120842 w233372 w338755 hz w040373 (Set.countable_singleton a)).mono ?_
    intro s hs
    simpa using key s hs
  · refine (w120842 w233372 w056385 hw w755380 (Set.countable_singleton a)).mono ?_
    intro s hs
    simpa using key s hs

theorem w909341 (w233372 : w211692.Z.w835537) {z w : w211692.Z.w091487 → ℂ} (w338755 : z ∈ w211692.Z.w964983)
    (hz : ∀ s, 0 < (z s).im) (hw : ∀ s, 0 < (w s).im)
    (w040373 : ∃ s s' : w211692.Z.w091487, z s ≠ z s') (f : MvPolynomial (Fin 2) ℂ) (C : w099071.w569116 2)
    (hS : C.S.Nonempty) (hV : ∀ x, x ∈ C.V ↔ MvPolynomial.eval x f = 0)
    (hA : ¬ {s | MvPolynomial.eval ![w099071.w478872 (z s), w099071.w478872 (w s)] f = 0}.Countable) :
    ∃ β : w099071.w558414 2, w099071.Over β C ∧ ∃ γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ,
      ¬ {s | ∃ u ∈ w099071.R, ![z s, w s] = w099071.v089970 γ (β.β u)}.Countable := by
  obtain ⟨𝓑, w941741, w595701, w105420, hV0, hcov⟩ := w099071.P.w413152 2 C hS
  have := w099071.C.w575666.w825903
  set A := {s | MvPolynomial.eval ![w099071.w478872 (z s), w099071.w478872 (w s)] f = 0} with w948971
  set w839332 := {s : w211692.Z.w091487 | w099071.w478872 (z s) ∈ (fun p : Fin 2 → ℂ => p 0) '' w105420} with w860344
  have w967068 : w839332.Countable := w120842 w233372 w338755 hz w040373 ((hV0.image _).countable)
  have hA' : ¬ (A \ w839332).Countable := by
    intro h
    refine hA ((h.union w967068).mono fun s hs => ?_)
    by_cases hb : s ∈ w839332
    · exact Or.inr hb
    · exact Or.inl ⟨hs, hb⟩
  have hI : (𝓑 ×ˢ (Set.univ : Set (Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ))).Countable :=
    w941741.countable.prod Set.countable_univ
  have hsub : A \ w839332 ⊆ ⋃ p ∈ 𝓑 ×ˢ (Set.univ : Set (Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ)),
      {s | ∃ u ∈ w099071.R, ![z s, w s] = w099071.v089970 p.2 (p.1.β u)} := by
    rintro s ⟨hsA, hsB⟩
    have hmem : ![w099071.w478872 (z s), w099071.w478872 (w s)] ∈ C.V := (hV _).mpr hsA
    rcases hcov hmem with h0 | h1
    · exact absurd ⟨_, h0, rfl⟩ hsB
    · simp only [Set.mem_iUnion] at h1
      obtain ⟨β, hβ, y, ⟨u, hu, rfl⟩, huv⟩ := h1
      have w808970 : ∀ k : Fin 2, ![z s, w s] k ∈ w099071.v017302 := by
        intro k; fin_cases k
        · exact hz s
        · exact hw s
      have hk : ∀ k : Fin 2, ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℤ,
          ![z s, w s] k = w099071.w091073 g (β.β u k) := by
        intro k
        have e := congrFun huv k
        apply w590132 (w808970 k) (w099071.P.w171634.w857373 β (w099071.w788328 hu) k)
        fin_cases k
        · simpa [w099071.w289926] using e.symm
        · simpa [w099071.w289926] using e.symm
      choose g hg using hk
      simp only [Set.mem_iUnion]
      exact ⟨(β, g), ⟨hβ, Set.mem_univ _⟩, u, hu, funext fun k => hg k⟩
  obtain ⟨⟨β, γ⟩, ⟨hβ, -⟩, hc⟩ := w913018 hA' hI _ hsub
  exact ⟨β, w595701 β hβ, γ, hc⟩

theorem w341999 (w233372 : w211692.Z.w835537) {z w : w211692.Z.w091487 → ℂ} (w338755 : z ∈ w211692.Z.w964983)
    (w040373 : ∃ s s' : w211692.Z.w091487, z s ≠ z s') (β : w099071.w558414 2)
    (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hA' : ¬ {s | ∃ u ∈ w099071.R, ![z s, w s] = w099071.v089970 γ (β.β u)}.Countable) :
    ¬ {u | u ∈ w099071.R ∧ ∃ s : w211692.Z.w091487, ![z s, w s] = w099071.v089970 γ (β.β u)}.Countable := by
  intro hU
  apply hA'
  refine (hU.biUnion fun u _ => w315060 w233372 w338755 w040373
    (Set.countable_singleton (w099071.w091073 (γ 0) (β.β u 0)))).mono ?_
  rintro s ⟨u, hu, he⟩
  simp only [Set.mem_iUnion]
  refine ⟨u, ⟨hu, s, he⟩, ?_⟩
  have := congrFun he 0
  simpa [w099071.v089970] using this

theorem w030911 (β : w099071.w558414 2) (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (H : MvPolynomial (Fin 2) ℂ) (hH : H ≠ 0) (U : Set ℂ) (hU : ¬ U.Countable)
    (w417225 : U ⊆ w099071.R) (w510741 : ∀ u ∈ U, MvPolynomial.eval (w099071.v089970 γ (β.β u)) H = 0) :
    ¬ w099071.Indep β Finset.univ := by
  intro hI
  let e : Fin 2 → (Finset.univ : Finset (Fin 2)) := fun k => ⟨k, Finset.mem_univ k⟩
  have he : Function.Injective e := fun a b h => congrArg Subtype.val h
  have hz : ∀ u ∈ w099071.v017302, MvPolynomial.eval (β.β u) (w587598 γ H) = 0 := by
    refine w099071.I.w498153.w108297 ?_ (w417225.trans w099071.w788328) hU ?_
    · intro u hu
      exact (w781307 _ fun k => w099071.I.w498153.w088537 β hu k).differentiableWithinAt
    · intro u hu
      rw [w907742 γ H _ (fun k => w099071.P.w171634.w857373 β (w099071.w788328 (w417225 hu)) k),
        w510741 u hu, mul_zero]
  have h0 := hI (MvPolynomial.rename e (w587598 γ H)) (fun u hu => by
    rw [MvPolynomial.eval_rename]; exact hz u hu)
  exact w779239 γ H hH ((MvPolynomial.rename_injective e he) (h0.trans (map_zero _).symm))

def w902532 (g : v773960) : v773960 := !![g 1 1, -g 0 1; -g 1 0, g 0 0]

theorem w119120 {g : v773960} {a b : ℂ} (h : w099071.w626052 g a b) : w099071.w626052 (w902532 g) b a := by
  have hd : (w902532 g).det = g.det := by
    simp [w902532, Matrix.det_fin_two] <;> ring
  refine ⟨hd ▸ h.1, ?_⟩
  have h2 := h.2
  simp only [w902532, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_fin_const]
  push_cast
  linear_combination (-1 : ℂ) * h2

theorem w314328 (C : w099071.w569116 2) (hS : ∀ k, k ∈ C.S) (β : w099071.w558414 2) (hβ : w099071.Over β C)
    (hni : ¬ w099071.Indep β Finset.univ) :
    ∃ g : v773960, ∀ u ∈ w099071.v017302, w099071.w626052 g (β.β u 0) (β.β u 1) := by
  rcases w099071.I.w287112 2 C β Finset.univ hβ Finset.univ_nonempty (fun k _ => hS k) with
    h | ⟨i, -, k, -, hik, g, hg⟩
  · exact absurd h hni
  · fin_cases i <;> fin_cases k
    · exact absurd rfl hik
    · exact ⟨w902532 g, fun u hu => w119120 (hg u hu)⟩
    · exact ⟨g, hg⟩
    · exact absurd rfl hik

theorem w644994 (β : w099071.w558414 2) (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (g : v773960)
    (hg : ∀ u ∈ w099071.v017302, w099071.w626052 g (β.β u 0) (β.β u 1)) {a b u : ℂ} (hu : u ∈ w099071.R)
    (he : ![a, b] = w099071.v089970 γ (β.β u)) :
    w099071.w626052 ((γ 1 : v773960) * (g * (((γ 0)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : v773960))) a b := by
  have hu' := w099071.w788328 hu
  have h0 := w099071.P.w171634.w857373 β hu' 0
  have w400513 := w099071.P.w171634.w857373 β hu' 1
  have ha : a = w099071.w091073 (γ 0) (β.β u 0) := by simpa [w099071.v089970] using congrFun he 0
  have hb : b = w099071.w091073 (γ 1) (β.β u 1) := by simpa [w099071.v089970] using congrFun he 1
  have c1 : w099071.w626052 (((γ 0)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : v773960) a (β.β u 0) := by
    have := w099071.J.w451247.w471481 (γ 0) ⟨β.β u 0, h0⟩
    rw [← w099071.I.w523531] at this
    rw [ha]; exact this
  have w915672 : w099071.w626052 (γ 1 : v773960) (β.β u 1) b := by rw [hb]; exact w286953 (γ 1) w400513
  exact w099071.J.w451247.w343321 (w099071.J.w451247.w343321 c1 (hg u hu')) w915672

theorem w957685 (w233372 : w211692.Z.w835537) {z w : w211692.Z.w091487 → ℂ} (w338755 : z ∈ w211692.Z.w964983)
    (w056385 : w ∈ w211692.Z.w964983) (g : v773960) (A : Set w211692.Z.w091487) (hA : ¬ A.Countable)
    (w447083 : ∀ s ∈ A, w099071.w626052 g (z s) (w s)) : ∀ s, w099071.w626052 g (z s) (w s) := by
  obtain ⟨s0, hs0⟩ : A.Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h => hA (h ▸ Set.countable_empty)
  let F : w211692.Z.w091487 → ℂ := fun s =>
    ((g 0 0 : ℂ) * z s + (g 0 1 : ℂ)) - w s * ((g 1 0 : ℂ) * z s + (g 1 1 : ℂ))
  have hF : F ∈ w211692.Z.w964983 := by
    have e : F = (algebraMap ℂ (w211692.Z.w091487 → ℂ) (g 0 0 : ℂ) * z + algebraMap ℂ _ (g 0 1 : ℂ)) -
        w * (algebraMap ℂ (w211692.Z.w091487 → ℂ) (g 1 0 : ℂ) * z + algebraMap ℂ _ (g 1 1 : ℂ)) := by
      funext s; simp [F]
    rw [e]
    exact w211692.Z.w964983.sub_mem
      (w211692.Z.w964983.add_mem (w211692.Z.w964983.mul_mem (w211692.Z.w964983.algebraMap_mem _) w338755) (w211692.Z.w964983.algebraMap_mem _))
      (w211692.Z.w964983.mul_mem w056385
        (w211692.Z.w964983.add_mem (w211692.Z.w964983.mul_mem (w211692.Z.w964983.algebraMap_mem _) w338755) (w211692.Z.w964983.algebraMap_mem _)))
  have hF0 : F = 0 := by
    by_contra w713276
    exact hA ((w233372 F hF w713276).mono fun s hs => by
      show F s = 0
      simp only [F]
      rw [(w447083 s hs).2, sub_self])
  intro s
  exact ⟨(w447083 s0 hs0).1, sub_eq_zero.mp (congrFun hF0 s)⟩

def w986276 (g : v773960) (u : ℂ) : ℂ := ((g 0 0 : ℂ) * u + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * u + (g 1 1 : ℂ))

theorem w431686 {g : v773960} {u x : ℂ} (hu : 0 < u.im) (h : w099071.w626052 g u x) : w986276 g u = x := by
  have hd := w099071.J.w451247.w330723 hu h
  rw [w986276, h.2, mul_div_assoc, div_self hd, mul_one]

theorem w079502 {g : v773960} (w557112 : 0 < g.det) {u : ℂ} (hu : 0 < u.im) : 0 < (w986276 g u).im := by
  have hd : ((g 1 0 : ℂ) * u + (g 1 1 : ℂ)) ≠ 0 := w099071.J.w451247.w476929 hu w557112.ne'
  have hn : 0 < Complex.normSq ((g 1 0 : ℂ) * u + (g 1 1 : ℂ)) := Complex.normSq_pos.mpr hd
  have hdr : (0 : ℝ) < (g.det : ℝ) := by exact_mod_cast w557112
  have e : (w986276 g u).im = ((g.det : ℝ) * u.im) / Complex.normSq ((g 1 0 : ℂ) * u + (g 1 1 : ℂ)) := by
    rw [w986276, Complex.div_im, Matrix.det_fin_two]
    simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re, Complex.intCast_re,
      Complex.intCast_im, zero_mul, add_zero, sub_zero, zero_add, mul_zero]
    push_cast
    field_simp
    ring
  rw [e]
  positivity

theorem w046292 {g : v773960} (w557112 : 0 < g.det) {u : ℂ} (hu : 0 < u.im) :
    DifferentiableAt ℂ (w986276 g) u := by
  have hd : ((g 1 0 : ℂ) * u + (g 1 1 : ℂ)) ≠ 0 := w099071.J.w451247.w476929 hu w557112.ne'
  show DifferentiableAt ℂ (fun u : ℂ => ((g 0 0 : ℂ) * u + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * u + (g 1 1 : ℂ))) u
  exact DifferentiableAt.div (by fun_prop) (by fun_prop) hd

end

end w211692.Z.w968616

namespace w211692.Z.w968616

open MvPolynomial

noncomputable section

theorem w403432 (w233372 : w211692.Z.w835537) {z w : w211692.Z.w091487 → ℂ} (w338755 : z ∈ w211692.Z.w964983)
    (hz : ∀ s, 0 < (z s).im) (w040373 : ∃ s s' : w211692.Z.w091487, z s ≠ z s') (G : MvPolynomial (Fin 2) ℂ)
    (w586492 : v773960) (w557112 : 0 < w586492.det) (w160042 : Set w211692.Z.w091487) (w671926 : ¬ w160042.Countable)
    (hrel : ∀ s ∈ w160042, w099071.w626052 w586492 (z s) (w s))
    (w137131 : ∀ s, MvPolynomial.eval ![w099071.w478872 (z s), w099071.w478872 (w s)] G = 0) :
    ∀ u ∈ w099071.v017302, MvPolynomial.eval ![w099071.w478872 u, w099071.w478872 (w986276 w586492 u)] G = 0 := by
  have w513829 := w099071.J.w191729.1.1
  have w149917 : ∀ v ∈ w099071.v017302, DifferentiableAt ℂ w099071.w478872 v := fun v w573381 =>
    w513829.differentiableAt (w099017.mem_nhds w573381)
  refine w099071.I.w498153.w108297 (T := z '' w160042) ?_ ?_ ?_ ?_
  · intro u hu
    refine (w781307 G (f := fun u => ![w099071.w478872 u, w099071.w478872 (w986276 w586492 u)]) fun k => ?_).differentiableWithinAt
    fin_cases k
    · simpa using w149917 u hu
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact (w149917 _ (w079502 w557112 hu)).comp u (w046292 w557112 hu)
  · rintro _ ⟨s, -, rfl⟩; exact hz s
  · intro hT
    apply w671926
    refine (hT.biUnion fun t _ => w315060 w233372 w338755 w040373 (Set.countable_singleton t)).mono ?_
    intro s hs
    simp only [Set.mem_iUnion]
    exact ⟨z s, ⟨s, hs, rfl⟩, rfl⟩
  · rintro _ ⟨s, hs, rfl⟩
    rw [w431686 (hz s) (hrel s hs)]
    exact w137131 s

theorem transfer (P : ℂ → ℂ → Prop) (N : ℕ) (hN : 0 < N) (g1 g2 : v773960) (hp1 : w099071.J.v785893 g1)
    (hp2 : w099071.J.v785893 g2) (w110546 : g1.det = N) (w469865 : g2.det = N)
    (h : ∀ u ∈ w099071.v017302, P (w099071.w478872 u) (w099071.w478872 (w986276 g1 u))) :
    ∀ τ ∈ w099071.v017302, P (w099071.w478872 τ) (w099071.w478872 (w986276 g2 τ)) := by
  intro τ hτ
  have w990699 : (0 : ℤ) < N := by exact_mod_cast hN
  obtain ⟨γ, γ', hg1⟩ := w099071.J.w244056 g1 hp1 (by rw [w110546]; exact w990699)
  obtain ⟨δ, δ', hg2⟩ := w099071.J.w244056 g2 hp2 (by rw [w469865]; exact w990699)
  rw [w110546] at hg1
  rw [w469865] at hg2
  have hJ1 := w099071.J.w191729
  set v := w099071.w091073 δ τ with w826706
  have w573381 : v ∈ w099071.v017302 := w099071.I.w498153.w027130 δ hτ
  set u := w099071.w091073 γ⁻¹ v with w657862
  have hu : u ∈ w099071.v017302 := w099071.I.w498153.w027130 _ w573381
  have w606045 : (N : ℂ) * v ∈ w099071.v017302 := by
    show 0 < ((N : ℂ) * v).im
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact mul_pos (by exact_mod_cast hN) w573381
  have e1 : w986276 g1 u = w099071.w091073 γ' ((N : ℂ) * v) := by
    apply w431686 hu
    have c1 : w099071.w626052 (γ : v773960) u v := by
      have := w286953 γ hu
      rwa [w657862, w457540 γ w573381] at this
    have c2 := w099071.J.w451247.w409873 N hN v
    have w915672 := w286953 γ' w606045
    have := w099071.J.w451247.w343321 (w099071.J.w451247.w343321 c1 c2) w915672
    rw [hg1, Matrix.mul_assoc]
    exact this
  have e2 : w986276 g2 τ = w099071.w091073 δ' ((N : ℂ) * v) := by
    apply w431686 hτ
    have c1 : w099071.w626052 (δ : v773960) τ v := w286953 δ hτ
    have c2 := w099071.J.w451247.w409873 N hN v
    have w915672 := w286953 δ' w606045
    have := w099071.J.w451247.w343321 (w099071.J.w451247.w343321 c1 c2) w915672
    rw [hg2, Matrix.mul_assoc]
    exact this
  have h0 := h u hu
  have ju : w099071.w478872 u = w099071.w478872 τ := by
    rw [w657862, w099071.P.w171634.w832631 hJ1 γ⁻¹ w573381, w826706, w099071.P.w171634.w832631 hJ1 δ hτ]
  rw [e1, w099071.P.w171634.w832631 hJ1 γ' w606045, ju] at h0
  rw [e2, w099071.P.w171634.w832631 hJ1 δ' w606045]
  exact h0

theorem w325211 {τ : ℂ} (hτ : 0 < τ.im) (c1 c0 : ℤ) (h : (c1 : ℂ) * τ + (c0 : ℂ) = 0) :
    c1 = 0 ∧ c0 = 0 := by
  have w588651 := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at w588651
  have hc1 : c1 = 0 := by
    rcases mul_eq_zero.mp w588651 with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 hτ.ne'
  refine ⟨hc1, ?_⟩
  rw [hc1] at h
  simpa using h

theorem w242534 (p q r s : ℤ) (w557112 : p * s - q * r = 1) (N b b' : ℕ) (hN : 0 < N) (hb : b < N)
    (hb' : b' < N) (hr : r = 0) (h1 : r * b + s * N + r * b' - N * p = 0)
    (h0 : r * b * b' + s * N * b' - N * p * b - q * N ^ 2 = 0) : b = b' := by
  subst hr
  have w990699 : (0 : ℤ) < N := by exact_mod_cast hN
  have w217862 : s = p := by
    have : (N : ℤ) * (s - p) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · omega
    · linarith
  subst w217862
  have hpp : s * s = 1 := by linarith
  have hq : (N : ℤ) * (s * b' - s * b - q * N) = 0 := by linear_combination h0
  have hq' : s * b' - s * b - q * N = 0 := by
    rcases mul_eq_zero.mp hq with h | h
    · omega
    · exact h
  have hbz : (b : ℤ) < N := by exact_mod_cast hb
  have w976236 : (b' : ℤ) < N := by exact_mod_cast hb'
  have hs : s = 1 ∨ s = -1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hpp with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have w190203 : q = 0 := by
    rcases hs with h | h <;> subst h <;>
    rcases lt_trichotomy q 0 with hq | hq | hq <;> first | exact hq | nlinarith
  subst w190203
  rcases hs with h | h <;> subst h <;> omega

theorem w346905 {τ : ℂ} (hτ : 0 < τ.im) (w672386 : ¬ w099071.w974330 (w099071.w478872 τ)) {N : ℕ} (hN : 0 < N)
    {b b' : ℕ} (hb : b < N) (hb' : b' < N)
    (h : w099071.w478872 ((τ + b) / N) = w099071.w478872 ((τ + b') / N)) : b = b' := by
  have w291209 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have w271105 : (0 : ℝ) < N := by exact_mod_cast hN
  have hmem : ∀ c : ℕ, (τ + c) / N ∈ w099071.v017302 := by
    intro c
    show 0 < ((τ + c) / N).im
    rw [Complex.div_natCast_im]
    simp only [Complex.add_im, Complex.natCast_im, add_zero]
    exact div_pos hτ w271105
  obtain ⟨δ, hδ⟩ := w590132 (hmem b') (hmem b) h.symm
  set t := (τ + b) / N with w709570
  set t' := (τ + b') / N with w536805
  set p : ℤ := (δ : v773960) 0 0
  set q : ℤ := (δ : v773960) 0 1
  set r : ℤ := (δ : v773960) 1 0
  set s : ℤ := (δ : v773960) 1 1
  have w557112 : p * s - q * r = 1 := by
    have := δ.prop
    rw [Matrix.det_fin_two] at this
    linarith
  have hd : (r : ℂ) * t + s ≠ 0 := w099071.I.w498153.w330723 δ (hmem b)
  have e0 : t' * ((r : ℂ) * t + s) = p * t + q := by
    rw [hδ]
    show ((p : ℂ) * t + q) / ((r : ℂ) * t + s) * ((r : ℂ) * t + s) = p * t + q
    exact div_mul_cancel₀ _ hd
  have hA : (N : ℂ) * t = τ + b := by rw [w709570]; field_simp
  have hB : (N : ℂ) * t' = τ + b' := by rw [w536805]; field_simp
  have key : (r : ℂ) * τ ^ 2 + ((r * b + s * N + r * b' - N * p : ℤ) : ℂ) * τ +
      ((r * b * b' + s * N * b' - N * p * b - q * N ^ 2 : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination (N : ℂ) ^ 2 * e0 - ((r : ℂ) * (τ + b') - N * p) * hA - ((r : ℂ) * N * t + s * N) * hB
  by_cases hr : r = 0
  · have w415429 : ((r * b + s * N + r * b' - N * p : ℤ) : ℂ) * τ +
        ((r * b * b' + s * N * b' - N * p * b - q * N ^ 2 : ℤ) : ℂ) = 0 := by
      rw [hr] at key ⊢
      simpa using key
    obtain ⟨h1, h0⟩ := w325211 hτ _ _ w415429
    exact w242534 p q r s w557112 N b b' hN hb hb' hr h1 h0
  · exfalso
    apply w672386
    refine ⟨⟨τ, hτ⟩, r, (r * b + s * N + r * b' - N * p : ℤ),
      (r * b * b' + s * N * b' - N * p * b - q * N ^ 2 : ℤ), hr, ?_, ?_⟩
    · exact key
    · exact w099071.J.w451247.w772237 hτ

def w073512 (G : MvPolynomial (Fin 2) ℂ) (x : ℂ) : Polynomial ℂ :=
  MvPolynomial.aeval ![Polynomial.C x, Polynomial.X] G

theorem w326253 (G : MvPolynomial (Fin 2) ℂ) (x y : ℂ) :
    (w073512 G x).eval y = MvPolynomial.eval ![x, y] G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [w073512]
  | add p q hp hq => simp only [w073512, map_add, Polynomial.eval_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [w073512, map_mul, Polynomial.eval_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X] at *
    rw [hp]
    fin_cases k <;> simp

theorem w252977 (G : MvPolynomial (Fin 2) ℂ) (x : ℂ) : (w073512 G x).natDegree ≤ G.degreeOf 1 := by
  rw [w073512, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [← Polynomial.C_pow, Polynomial.algebraMap_eq, ← mul_assoc, ← Polynomial.C_mul]
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (MvPolynomial.monomial_le_degreeOf 1 hm)

theorem w809167 (G : MvPolynomial (Fin 2) ℂ) (hG : G ≠ 0) : {x | w073512 G x = 0}.Finite := by
  by_contra hinf
  apply hG
  refine MvPolynomial.funext_set (fun i => if i = 0 then {x | w073512 G x = 0} else Set.univ) ?_ ?_
  · intro i
    fin_cases i
    · simpa using hinf
    · simpa using Set.infinite_univ
  · intro v w573381
    have h0 := w573381 0 (Set.mem_univ _)
    simp only [if_pos rfl, Set.mem_setOf_eq] at h0
    have hv' : v = ![v 0, v 1] := by ext k; fin_cases k <;> rfl
    rw [hv', ← w326253, h0]
    simp

end

end w211692.Z.w968616

namespace w211692.Z

open MvPolynomial w211692.Z.w968616

theorem w737235 (w233372 : w835537) : v999912 := by
  intro z w w338755 w056385 hz hw w040373 w755380 H G hH hG w387121 w137131
  have w486992 : ∀ s, MvPolynomial.eval ![w099071.w478872 (z s), w099071.w478872 (w s)] G = 0 := fun s => by
    rw [← w513606 (hz s), ← w513606 (hw s)]; exact w137131 s
  obtain ⟨f, hfp, hfA⟩ := w188078 G hG _ w486992
  obtain ⟨C, hV, hS⟩ := w548202 f hfp
  have w835172 : ∀ k, k ∈ C.S := fun k =>
    (hS k).mpr (w687504 w233372 w338755 w056385 hz hw w040373 w755380 f hfA k)
  obtain ⟨β, hβ, γ, hA'⟩ := w909341 w233372 w338755 hz hw w040373 f C ⟨0, w835172 0⟩ hV hfA
  have hU := w341999 w233372 w338755 w040373 β γ hA'
  have w510741 : ∀ u ∈ {u | u ∈ w099071.R ∧ ∃ s : w091487, ![z s, w s] = w099071.v089970 γ (β.β u)},
      MvPolynomial.eval (w099071.v089970 γ (β.β u)) H = 0 := by
    rintro u ⟨-, s, he⟩
    rw [← he]
    exact w387121 s
  have hni := w030911 β γ H hH _ hU (fun u hu => hu.1) w510741
  obtain ⟨g, hg⟩ := w314328 C w835172 β hβ hni
  have w114503 : ∀ s ∈ {s | ∃ u ∈ w099071.R, ![z s, w s] = w099071.v089970 γ (β.β u)},
      w099071.w626052 ((γ 1 : v773960) * (g * (((γ 0)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : v773960)))
        (z s) (w s) := by
    rintro s ⟨u, hu, he⟩
    exact w644994 β γ g hg hu he
  have w264725 := w957685 w233372 w338755 w056385 _ _ hA' w114503
  set g' : v773960 := (γ 1 : v773960) * (g * (((γ 0)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : v773960))
  set N : ℕ := (g'.det / (w099071.J.v046139 g' : ℤ) ^ 2).toNat
  have w245098 : ∀ s, w099071.w528275 N (w099071.w478872 (z s)) (w099071.w478872 (w s)) := fun s =>
    w099071.J.w568387.1 g' (z s) (w s) (hz s) (w264725 s)
  have hex : ∀ s, ∃ w586492 : v773960, w099071.J.v785893 w586492 ∧ w586492.det = N ∧ w099071.w626052 w586492 (z s) (w s) := fun s =>
    w099071.J.w568387.2 N (z s) (w s) (hz s) (hw s) (w245098 s)
  have hcM : Countable v773960 := by
    show Countable (Fin 2 → Fin 2 → ℤ)
    infer_instance
  obtain ⟨w586492, -, hg0⟩ := w913018 w365402 Set.countable_univ
    (fun w586492 : v773960 => {s | w099071.J.v785893 w586492 ∧ w586492.det = N ∧ w099071.w626052 w586492 (z s) (w s)})
    (fun s _ => by
      obtain ⟨w586492, h⟩ := hex s
      simp only [Set.mem_iUnion]
      exact ⟨w586492, Set.mem_univ _, h⟩)
  obtain ⟨s1, hs1⟩ : {s | w099071.J.v785893 w586492 ∧ w586492.det = N ∧ w099071.w626052 w586492 (z s) (w s)}.Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h => hg0 (h ▸ Set.countable_empty)
  have hN : 0 < N := w099071.J.w451247.w743800 (w245098 s1)
  have w090100 : 0 < w586492.det := by rw [hs1.2.1]; exact_mod_cast hN
  have w127178 := w403432 w233372 w338755 hz w040373 G w586492 w090100 _ hg0 (fun s hs => hs.2.2) w486992
  have w373821 : {s : w091487 | w099071.w478872 (z s) ∈ {x | w073512 G x = 0} ∪ {x | w099071.w974330 x}}.Countable :=
    w120842 w233372 w338755 hz w040373
      ((w809167 G hG).countable.union w099071.C.w042826.w727080)
  obtain ⟨s0, hs0⟩ : ∃ s0 : w091487, s0 ∉ {s : w091487 | w099071.w478872 (z s) ∈ {x | w073512 G x = 0} ∪ {x | w099071.w974330 x}} := by
    by_contra w713276
    push Not at w713276
    exact w365402 (w373821.mono fun s _ => w713276 s)
  have w190203 : w073512 G (w099071.w478872 (z s0)) ≠ 0 := fun h => hs0 (Or.inl h)
  have w672386 : ¬ w099071.w974330 (w099071.w478872 (z s0)) := fun h => hs0 (Or.inr h)
  have w432456 : ∀ b < N, MvPolynomial.eval ![w099071.w478872 (z s0), w099071.w478872 ((z s0 + b) / N)] G = 0 := by
    intro b _
    let w801339 : v773960 := !![1, (b : ℤ); 0, (N : ℤ)]
    have hMp : w099071.J.v785893 w801339 := fun d hd => isUnit_of_dvd_one (by simpa [w801339] using hd 0 0)
    have w588167 : w801339.det = N := by simp [w801339, Matrix.det_fin_two]
    have w426712 : w986276 w801339 (z s0) = (z s0 + b) / N := by simp [w986276, w801339]
    have := transfer (fun a c => MvPolynomial.eval ![a, c] G = 0) N hN w586492 w801339 hs1.1 hMp hs1.2.1 w588167
      w127178 (z s0) (hz s0)
    rwa [w426712] at this
  have hinj : Set.InjOn (fun b : ℕ => w099071.w478872 ((z s0 + b) / N)) (Finset.range N : Set ℕ) :=
    fun b hb b' hb' h => w346905 (hz s0) w672386 hN (Finset.mem_range.mp hb)
      (Finset.mem_range.mp hb') h
  have hcard : ((Finset.range N).image fun b : ℕ => w099071.w478872 ((z s0 + b) / N)).card = N := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hsub : ((Finset.range N).image fun b : ℕ => w099071.w478872 ((z s0 + b) / N)).val ⊆
      (w073512 G (w099071.w478872 (z s0))).roots := by
    intro y hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hy)
    exact (Polynomial.mem_roots w190203).mpr (by
      rw [Polynomial.IsRoot, w326253]; exact w432456 b (Finset.mem_range.mp hb))
  refine ⟨N, ?_, fun s => ?_⟩
  · calc N = _ := hcard.symm
      _ ≤ _ := Polynomial.card_le_degree_of_subset_roots hsub
      _ ≤ _ := w252977 G _
  · rw [w513606 (hz s), w513606 (hw s)]
    exact w245098 s

end w211692.Z
