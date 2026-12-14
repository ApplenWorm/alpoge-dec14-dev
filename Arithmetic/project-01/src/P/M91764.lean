import P.M64389
set_option autoImplicit false

noncomputable section
namespace w810138.w527224.R
open Matrix Complex Filter Topology
open w810138.w468798 (w541248 sym w074208 w624951 w052118 v996760 w925139 v017302 w468274 w177209 w990159)
open w810138.w250134 (IC w455416 w377109 v436134 val w059768 v827334 w357067 w418758)
variable {g M m n : ℕ}

section
variable {r : ℝ} {y : Fin n → ℂ} {u₀ : ℂ} {O : ValuationSubring ℂ} {f f' : ℂ → ℂ}
theorem w424345 (pu : w840114) (o : v166931 r y u₀ O) (h : w849500 r y f) : O.valuation (f u₀) ≤ 1 := by
  by_cases h0 : f u₀ = 0
  · simp [h0]
  obtain ⟨q, hq, a⟩ := pu _ r y f h ⟨u₀, o.1, h0⟩
  simpa using (o.2.2 _ _ _ _ h (w377019 r y).1 a (w377019 r y).2).2 hq
theorem w587188 (pu : w840114) (o : v166931 r y u₀ O) (h : w849500 r y f) (z : Tendsto (fun t : ℝ => f (t * I)) atTop (𝓝 0)) :
    O.valuation (f u₀) < 1 := by
  by_cases h0 : f u₀ = 0
  · simp [h0]
  obtain ⟨q, hq, a⟩ := pu _ r y f h ⟨u₀, o.1, h0⟩
  rcases hq.eq_or_lt with rfl | hq
  · obtain ⟨c, hc, b⟩ := w633270 a
    exact absurd (tendsto_nhds_unique b z) hc
  · simpa using (o.2.2 _ _ _ _ (w377019 r y).1 h (w377019 r y).2 a).not.2 hq.not_ge
theorem w841299 {a b : ℂ} (h : O.valuation a ≤ 1) (h' : O.valuation b ≤ 1) (e : a * b = 1) : O.valuation a = 1 := by
  refine le_antisymm h ?_
  have := mul_le_mul' (le_refl (O.valuation a)) h'
  rwa [← map_mul, e, map_one, mul_one] at this
end
theorem w145105 (hM : 0 < M) : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by
  have : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [← zpow_natCast, ← w994896.w228187]
  refine Eq.trans (congrArg ex ?_) (w994896.w158689 1)
  push_cast; field_simp
theorem w356003 (N : ℕ) (γ : w467740 g) : w994896.w687699 N γ.1 * w994896.w687699 N (γ⁻¹).1 = 1 ∧ w994896.w687699 N (γ⁻¹).1 * w994896.w687699 N γ.1 = 1 := by
  constructor <;> rw [← map_mul, ← Submonoid.coe_mul] <;> simp
theorem w506522 {N : ℕ} {γ : w467740 g} (h : w217070 N γ.1 1) : w217070 N (γ⁻¹).1 1 := w994896.w545402.2 (by
  have := (w356003 N γ).1
  rwa [w994896.w545402.1 h, map_one, one_mul, ← map_one (w994896.w687699 N)] at this)
theorem w093269 {ι : Type} [Fintype ι] [DecidableEq ι] {l : ℕ} {A B : Matrix ι ι ℤ} :
    w385141 l (A - B) ↔ w994896.w687699 l A = w994896.w687699 l B := w994896.w545402
theorem w577910 {l : ℕ} {a b : w467740 g} (h : w217070 l a.1 b.1 ∨ w217070 l a.1 (-b.1)) : w994896.w687699 l (w416691 a) = w994896.w687699 l (w416691 b) := by
  obtain ⟨ε, e1, e2⟩ : ∃ ε : ZMod l, ε * ε = 1 ∧ w994896.w687699 l a.1 = ε • w994896.w687699 l b.1 := by
    rcases h with h | h
    · exact ⟨1, by simp, by rw [one_smul]; exact w994896.w545402.1 h⟩
    · exact ⟨-1, by simp, by rw [w994896.w545402.1 h]; simp⟩
  have w694113 : w994896.w687699 l (b⁻¹).1 = ε • w994896.w687699 l (a⁻¹).1 := by
    rw [← mul_one (w994896.w687699 l (b⁻¹).1), ← (w356003 l a).1, e2, smul_mul_assoc, mul_smul_comm, ← mul_assoc,
      (w356003 l b).2, one_mul]
  ext p q
  have a1 := congrFun (congrFun e2 p.1) q.1
  have a2 := congrFun (congrFun w694113 q.2) p.2
  simp only [Matrix.smul_apply, smul_eq_mul, w994896.w594986] at a1 a2
  simp only [w994896.w594986, w416691, kroneckerMap_apply, transpose_apply, Int.cast_mul, a1, a2]
  ring
theorem w167250 {l : ℕ} (hl : l.Prime) {A N : v460876 g ℤ} {s b : ℤ} {v : w662671 g ℤ} (hs : ¬ (l : ℤ) ∣ s)
    (h : w385141 l (s • A - b • N)) (h' : w385141 l (w411305 N * v - v * w411305 N)) : w385141 l (w411305 A * v - v * w411305 A) := by
  have := Fact.mk hl
  have h0 : (s : ZMod l) ≠ 0 := fun e => hs ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
  rw [w093269, w994896.w105036, w994896.w105036] at h
  have e : (s : ZMod l) • w994896.w687699 l (w411305 A) = (b : ZMod l) • w994896.w687699 l (w411305 N) := by
    ext p q
    have a1 := congrFun (congrFun h p.1) q.1
    have a2 := congrFun (congrFun h q.2) p.2
    simp only [Matrix.smul_apply, smul_eq_mul, w994896.w594986, w411305, Matrix.sub_apply, kroneckerMap_apply,
      transpose_apply, Int.cast_mul, Int.cast_sub] at a1 a2 ⊢
    linear_combination (((1 : v460876 g ℤ) p.2 q.2 : ℤ) : ZMod l) * a1 - (((1 : v460876 g ℤ) p.1 q.1 : ℤ) : ZMod l) * a2
  rw [w093269, map_mul, map_mul] at h' ⊢
  refine smul_right_injective _ h0 ?_
  change _ • _ = _ • _
  rw [← smul_mul_assoc, ← mul_smul_comm, e, smul_mul_assoc, mul_smul_comm, h']
theorem w340430 (γ R : w467740 g) (h : (R.1 - 1) * (R.1 - 1) = 0) (h' : w238469 (R.1 - 1)) :
    ((γ * R * γ⁻¹).1 - 1) * ((γ * R * γ⁻¹).1 - 1) = 0 ∧ w238469 ((γ * R * γ⁻¹).1 - 1) := by
  have a1 : γ.1 * (γ⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
  have a2 : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
  have e : (γ * R * γ⁻¹).1 - 1 = γ.1 * (R.1 - 1) * (γ⁻¹).1 := by rw [mul_sub, sub_mul, mul_one, a1]; rfl
  have a3 := SymplecticGroup.mem_iff'.1 γ.2
  rw [e]
  generalize R.1 - 1 = N at h h' ⊢
  generalize (γ⁻¹).1 = w at a1 a2 ⊢
  refine ⟨by rw [mul_assoc, mul_assoc γ.1 N w, ← mul_assoc w, a2, one_mul, ← mul_assoc, mul_assoc γ.1, h]; simp, ?_⟩
  have w747348 : γ.1ᵀ * J (Fin g) ℤ = J (Fin g) ℤ * w := by rw [← mul_one (γ.1ᵀ * _), ← a1, ← mul_assoc, a3]
  have w583709 : J (Fin g) ℤ * γ.1 = wᵀ * J (Fin g) ℤ := by
    have := congrArg transpose w747348
    simpa [J_transpose] using this
  have : (γ.1 * N * w)ᵀ * J (Fin g) ℤ + J (Fin g) ℤ * (γ.1 * N * w) = wᵀ * (Nᵀ * J (Fin g) ℤ + J (Fin g) ℤ * N) * w := by
    rw [transpose_mul, transpose_mul, mul_assoc wᵀ, mul_assoc Nᵀ, w747348, ← mul_assoc (J _ _), ← mul_assoc (J _ _), w583709]
    simp only [mul_add, add_mul, mul_assoc]
  exact this.trans (by rw [show Nᵀ * J (Fin g) ℤ + J (Fin g) ℤ * N = 0 from h']; simp)
theorem w963817 (w079641 : v972529) (δ γ : w467740 g) {τ : w300491 g} (h : τ ∈ w499241 g) : v089970 (δ * γ).1 τ = v089970 δ.1 (v089970 γ.1 τ) := by
  rw [(w079641 g).1, (w079641 g).1, (w079641 g).1, Submonoid.coe_mul, w994896.w231131,
    (((w079641 g).2.2.2 _ ((w079641 g).2.1 γ).1).2 τ h).2.2 _ ((w079641 g).2.1 δ).1]
theorem w203602 (hA : w550012) (lv : v080436 g M) (hM : 0 < M) (c₀ : w529675 g M) {γ : w467740 g} (h : γ ∈ w006465 g M ∧ w217070 4 γ.1 1) {l : ℕ}
    (hl : 0 < l) : ∃ k : ℕ, ∀ τ ∈ w499241 g, w814753 M τ c₀ ≠ 0 → ∀ a,
      v482476 l c₀ (v089970 γ.1 τ) a = ex (1 / (8 * M ^ 2)) ^ k * v482476 l c₀ τ ((γ⁻¹).1 *ᵥ a) := by
  obtain ⟨-, k, hk⟩ := hA g M lv c₀ γ h.1 h.2
  obtain ⟨e, he⟩ : ∃ e, 8 * M ^ 2 = e + 1 := Nat.exists_eq_succ_of_ne_zero (by positivity)
  refine ⟨e * k, fun τ h1 h2 a => ?_⟩
  rw [((hk τ h1 h2).2.2 l hl).1, mulVec_mulVec, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, one_mulVec,
    ← mul_assoc, ← pow_add, ← add_one_mul, ← he, pow_mul, w145105 hM, one_pow, one_mul]
theorem w246621 (w187008 : w098449) (hM : 0 < M) {l : ℕ} (hl : l.Prime) (ho : Odd l) {τ : w300491 g} (hτ : τ ∈ w499241 g)
    {c₀ : w529675 g M} {O : ValuationSubring ℂ} (h2 : O.valuation (2 * l : ℂ) = 1) (le : ∀ a, O.valuation (v482476 l c₀ τ a) ≤ 1)
    {T : Finset (w529675 g M)} (hT : w590911 T) (one : ∀ c ∈ T, O.valuation (v455516 M c₀ τ c) = 1) {U : v574918 g → ℂ} {ω : ℂ}
    (w337208 : O.valuation ω = 1) {a b : w467740 g} (pa : w508730 32 a.1) (pb : w508730 32 b.1) (w425014 : v667774 ω U (v482476 l c₀ τ) O a.1)
    (w744003 : v667774 ω U (v482476 l c₀ τ) O b.1) : w994896.w687699 l (w416691 a) = w994896.w687699 l (w416691 b) := by
  obtain ⟨k, w425014⟩ := w425014
  obtain ⟨k', w744003⟩ := w744003
  have w012213 : ∀ x, (w814753 M τ c₀)⁻¹ * w259060 (2 * l) τ x = v482476 l c₀ τ x := fun x => by rw [v482476, div_eq_inv_mul]
  have h0 : ω ^ k ≠ 0 := pow_ne_zero k fun h => by simp [h] at w337208
  have F := w187008 g l hl ho τ hτ (w814753 M τ c₀)⁻¹ (ω ^ k' / ω ^ k) O a.1 b.1 h2
    (by rw [map_div₀, map_pow, map_pow, w337208]; simp)
    (fun c => by
      simp only [w012213]
      obtain ⟨c', hc', cl⟩ := hT.2 c
      choose x hx using cl
      refine ⟨le _, x, ?_⟩
      rw [show (l : ℤ) • c + (2 * (l : ℤ)) • x = (l : ℤ) • (c + (2 : ℤ) • x) by module,
        w535501 hM hl.pos (c := c') fun i => by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination hx i]
      exact one c' hc')
    pa pb (w994896.w545402.2 (congrArg _ (SymplecticGroup.mem_iff'.1 a.2)))
    (w994896.w545402.2 (congrArg _ (SymplecticGroup.mem_iff'.1 b.2))) fun x => by
      have := O.valuation.map_sub_lt (w744003 x) (w425014 x)
      rw [sub_sub_sub_cancel_left, ← mul_div_cancel₀ (ω ^ k') h0, mul_assoc, ← mul_sub, map_mul, map_pow, w337208, one_pow,
        one_mul] at this
      rwa [w012213, w012213]
  exact w577910 (F.imp (fun h => w994896.w217210.v873494 h (Dvd.intro_left _ rfl))
    fun h => w994896.w217210.v873494 h (Dvd.intro_left _ rfl))
theorem w635248 (w110828 : w193751) {β : ℂ → w541248 g} {b : w541248 g} (h : w977758 β b) {c₀ : w529675 g M} (h0 : w814753 M (sym b) c₀ ≠ 0) (l : ℕ)
    (a : v574918 g) : Tendsto (fun t : ℝ => v482476 l c₀ (sym (β (t * I))) a) atTop (𝓝 (v482476 l c₀ (sym b) a)) :=
  (w986046 w110828 h _).div (w986046 w110828 h _) h0

theorem w473494 (w079641 : v972529) (w110828 : w193751) (pu : w840114) (w059037 : w630782) (hA : w550012) (w187008 : w098449) (w450018 : w753270) : w505611 := by
  intro g M m n lv L _ _ _ I c₀ t X T ξ Y J 𝒮 Γ ρ r y β e l R γ κ u₀ O v v' hT hξ ty _ C B o z0 hl w138088 he w443008 u1 w780697 hκ
  obtain ⟨A1, A2⟩ := w059037 g M m n lv L I c₀ T ξ Y J 𝒮 Γ ρ r y β hT hξ C B
  replace A2 := A2 l hl.pos
  have ⟨w306891, ⟨_, ⟨hM, _⟩, _⟩, _⟩ := lv
  have pt : ∀ u ∈ v017302, w588642 I c₀ (v379739 (β u)) (v405800 (β u)) (β u).2 := fun u hu => (C.w715738 _ (B.2 u hu)).1
  have w313242 : Is I X (β u₀).2 t := by
    obtain ⟨-, φ, -, a2⟩ := C.w715738 _ (B.2 _ o.1)
    exact (funext a2 : (β u₀).2 = _) ▸ w819266 φ hξ ty
  have w235148 : ∀ k : ℕ, w849500 r y fun _ => ex (1 / (8 * M ^ 2)) ^ k := fun k =>
    w324987 (w770949 (A1 I.ζ) fun u hu => (pt u hu).2.2.2.2.1) k
  obtain ⟨k₁, w674330⟩ := w203602 hA lv hM c₀ (C.st false γ) hl.pos
  obtain ⟨k₂, w399631⟩ := w203602 hA lv hM c₀ (C.st true γ) hl.pos
  have w383021 : ∀ a, w849500 r y fun u => v482476 l c₀ (v089970 (ρ false γ).1 (v379739 (β u))) a := fun a =>
    w770949 (w643466 (w235148 k₁) (A2 _).1) fun u hu => (w674330 _ (pt u hu).1 (pt u hu).2.2.1 a).symm
  have w851666 : ∀ a, w849500 r y fun u => v482476 l c₀ (v089970 (ρ true γ).1 (v405800 (β u))) a := fun a =>
    w770949 (w643466 (w235148 k₂) (A2 _).2) fun u hu => (w399631 _ (pt u hu).2.1 (pt u hu).2.2.2.1 a).symm
  obtain ⟨g1, k₀, w630743⟩ := hA g M lv c₀ _ (C.st false γ).1 (C.st false γ).2
  obtain ⟨g2, k₃, w367541⟩ := hA g M lv c₀ _ (C.st true γ).1 (C.st true γ).2
  obtain ⟨w087246, w105579⟩ := C.w163620 γ _ (B.2 _ o.1)
  rw [show v379739 (w468274 γ.1 (β u₀)) = _ from w087246, show v405800 (w468274 γ.1 (β u₀)) = _ from w105579, (pt _ o.1).2.2.2.2.1]
  obtain ⟨p1, p2, w042049, w182631, -, w682313⟩ := pt _ o.1
  rcases t with ⟨T₀, c₁⟩ | ⟨Z₀, w, c₁⟩
  · obtain ⟨w525533, w607539, b, w277002, w747348, w583709⟩ := hκ rfl
    obtain ⟨-, k, w030712⟩ := hA g M lv c₀ κ w525533 (w994896.w217210.v873494 w607539 ⟨8, rfl⟩)
    obtain ⟨w437510, -, w908106⟩ := w030712 _ w747348.1 w277002
    have w582664 : sym (w177209 κ b) = v089970 κ.1 (sym b) := w809892 (w994896.w093076 w079641 κ w747348.1).1.1
    have w742214 : 32 ∣ 2 * M := Nat.mul_dvd_mul_left 2 w306891
    have pm : w508730 32 (ρ true γ * κ * (ρ false γ)⁻¹).1 := Or.inl (w994896.w545402.2 (by
      rw [Submonoid.coe_mul, Submonoid.coe_mul, map_mul, map_mul, w994896.w545402.1 (w994896.w217210.v873494 g2 w742214), w994896.w545402.1 w607539,
        w994896.w545402.1 (w506522 (w994896.w217210.v873494 g1 w742214))]; simp))
    have w337208 : O.valuation (ex (1 / (8 * M ^ 2))) = 1 := w557246.w725485 _ (by positivity) (w145105 hM)
    have rel : ∀ x, O.valuation (v482476 l c₀ (v089970 (ρ false γ).1 (v379739 (β u₀))) x - ex (1 / (8 * M ^ 2)) ^ (k₁ + k + k₃) *
        v482476 l c₀ (v089970 (ρ true γ).1 (v405800 (β u₀))) ((ρ true γ * κ * (ρ false γ)⁻¹).1 *ᵥ x)) < 1 := fun x => by
      rw [w674330 _ p1 w042049, Submonoid.coe_mul, Submonoid.coe_mul, ← mulVec_mulVec, ← mulVec_mulVec, pow_add, mul_assoc,
        ← ((w367541 _ p2 w182631).2.2 l hl.pos).1, pow_add, mul_assoc, ← mul_sub, map_mul, map_pow, w337208, one_pow, one_mul]
      generalize ((ρ false γ)⁻¹).1 *ᵥ x = a
      have t0 := (w635248 w110828 w747348 w277002 l a).sub
        ((w635248 w110828 w583709 (by rw [w582664]; exact w437510) l (κ.1 *ᵥ a)).const_mul (ex (1 / (8 * M ^ 2)) ^ k))
      rw [w582664, ← (w908106 l hl.pos).1 a, sub_self] at t0
      have := w587188 pu o (w521342 (A2 a).1 (w643466 (w235148 k) (A2 (κ.1 *ᵥ a)).2)) t0
      exact this
    refine ⟨fun _ => ⟨_, pm, _, rel⟩, ?_⟩
    rintro ⟨γ', pm', w638117, w269440⟩
    have le : ∀ i, O.valuation ((β u₀).2 i) ≤ 1 := fun i => by have := w424345 pu o (A1 i); exact this
    have w126279 : (2 * l : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast hl.ne_zero)
    have := w246621 w187008 hM hl (hl.odd_of_ne_two (by have := Nat.le_of_dvd hM w306891; omega))
      (w994896.w093076 w079641 (ρ true γ) p2).1
      (w841299 (by have := w424345 pu o (w003121 (2 * l)); push_cast at this; exact this)
        (by have := w424345 pu o (w003121 (2 * l)⁻¹); push_cast at this; exact this) (mul_inv_cancel₀ w126279))
      (fun a => by have := w424345 pu o (w851666 a); exact this) w313242.1 (fun c' hc' => by
        have := w313242.2.2.1
        rw [← Finset.mul_prod_erase _ _ hc', mul_left_comm] at this
        rw [(w367541 _ p2 w182631).2.1, ← (w682313 c').2]
        refine w841299 (le _) ?_ this
        rw [map_mul, map_prod]
        exact mul_le_one' (le _) (Finset.prod_le_one' fun _ _ => le _)) w337208 pm pm' ⟨_, rel⟩ w638117
    refine w093269.2 ?_
    rw [map_mul, map_mul, this, ← map_mul, ← map_mul]; exact w093269.1 w269440
  · refine ⟨by simp, ?_⟩
    rintro ⟨N, s, hs, w110838, ha⟩
    obtain ⟨s₀, -, az⟩ := pu _ r y _ (A1 I.z) ⟨u₀, o.1, z0⟩
    have w316332 : ρ false (γ * R * γ⁻¹) = ρ false γ * ρ false R * (ρ false γ)⁻¹ := by rw [map_mul, map_mul, map_inv]
    obtain ⟨c1, c2⟩ := w340430 (ρ false γ) _ u1 w780697
    rw [← w316332] at c1 c2
    obtain ⟨b, hb⟩ := w450018 g M lv c₀ (fun u => v089970 (ρ false γ).1 (v379739 (β u))) (fun u => (β u).2 I.z) _ e l s₀ N s hl w138088 he (C.st false _).1
      (C.st false _).2 c1 c2 (fun u hu => ⟨(w994896.w093076 w079641 _ (pt u hu).1).1, (w630743 _ (pt u hu).1 (pt u hu).2.2.1).1, by
        rw [w443008 u hu, show v379739 (w468274 R.1 (β u)) = _ from (C.w163620 R _ (B.2 u hu)).1, ← w963817 w079641 _ _ (pt u hu).1,
          ← w963817 w079641 _ _ (pt u hu).1, w316332, inv_mul_cancel_right], by rw [w443008 u hu]; rfl⟩) az w110838.1 fun a => by
        obtain ⟨η, D, k, ⟨hD, sl⟩, qc⟩ := ha a
        rw [← map_pow, ← map_pow] at sl
        obtain ⟨q, -, w564880⟩ := pu _ r y _ (w383021 ((4 : ℤ) • a + (2 * l : ℤ) • η)) ⟨u₀, o.1, fun h => by
          rw [h, zero_pow hD.ne', map_zero] at sl
          exact pow_ne_zero k z0 ((map_eq_zero _).1 sl.symm)⟩
        exact ⟨η, D, k, q, hD, w564880, le_antisymm
          ((o.2.2 _ _ _ _ (w324987 (A1 _) k) (w324987 (w383021 _) D) (w919039 az k) (w919039 w564880 D)).1 sl.ge)
          ((o.2.2 _ _ _ _ (w324987 (w383021 _) D) (w324987 (A1 _) k) (w919039 w564880 D) (w919039 az k)).1 sl.le), qc⟩
    exact w167250 hl hs hb w110838.2

end w810138.w527224.R
