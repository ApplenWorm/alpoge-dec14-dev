import P.M86378
import P.M26917

set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w786757
open Matrix w581521.L w581521.w476069 w581521.LT.A w380013 Complex Filter Topology
open w692049 (w555103)
variable {D : w063846} {l : ℕ} {𝔱 : w508236 D.n} {H : w555103 D.n l} {P : w427199 D.n ℂ} {σ τ : w509195} {i j k o o' : Fin D.n} {x : w295602 D.n ℂ}

variable (P σ i j) in
abbrev w287700 : Prop := (P⁻¹ * P.map σ) i j ≠ 0
variable (P x) in
def w833697 : Prop := ∀ σ : w509195, S σ (P *ᵥ x) = P *ᵥ x
theorem w486730 : S σ (w779527 j) = w779527 j := funext fun i => show σ (w779527 j i) = _ by by_cases e : i = j <;> simp [e]
theorem w790483 (s : Std H) {ν h h'} (a : v405338 H ν h) (b : v405338 H ν h') : h = h' :=
  sub_eq_zero.1 (w640391 s (sub_mem a.1 b.1) fun i _ _ => by rw [map_sub, a.2, b.2, sub_self])
theorem w899649 (c : x ∈ w757551 H) : v599770 H i (S σ x) = σ (v599770 H i x) := smul_left_injective ℂ (w243598 (i := i)) (by
  simp only [← w440546 (w942573 σ c)]
  rw [← w486730 (σ := σ), ← w474321, w440546 c, w768669])
theorem w572886 (s : Std H) {ν h} (a : v405338 H ν h) : S σ h = h := w790483 s ⟨w942573 σ a.1, fun i => by rw [w899649 a.1, a.2, map_intCast]⟩ a
namespace w558391
variable (d : w558391 D 𝔱 H P)
include d
theorem w731930 (σ x) : S σ (P *ᵥ x) = P *ᵥ (P⁻¹ * P.map σ) *ᵥ S σ x := by rw [← mulVec_mulVec, d.w830936, w768181]
theorem w469138 : P *ᵥ w779527 j ≠ 0 := fun z => w243598 (by rw [← d.v836415 (w779527 _), z, mulVec_zero])
theorem inj : Function.Injective P.mulVec := mulVec_injective_of_isUnit d.un
theorem w535553 {c : ℂ} (e : S σ (P *ᵥ w779527 j) = c • P *ᵥ w779527 i) : w287700 P σ i j := fun z => w699584 (σ := σ) d.w469138 (by
  have := congrFun (d.inj ((d.w731930 σ _).symm.trans (e.trans (mulVec_smul _ _ _).symm))) i
  rw [w486730, mulVec_single_one, col_apply, z] at this
  rw [e, show c = 0 by simpa using this.symm, zero_smul])
theorem w801719 (r : w287700 P σ i j) (f : H.wt j ≠ 0) : S σ (P *ᵥ w779527 j) = (P⁻¹ * P.map σ) i j • P *ᵥ w779527 i := by
  rw [d.w731930, w486730, (d.sj σ).v345744 r ((d.sj σ).w312908 r f), mulVec_smul]
theorem w402764 (σ j) : ∃ i, w287700 P σ i j := by
  by_contra! f
  exact w699584 (σ := σ) (d.w469138 (j := j)) (by rw [d.w731930, w486730, show _ *ᵥ w779527 j = 0 from funext fun i => by simpa using f i, mulVec_zero])
theorem w344792 (r : w287700 P σ i j) (r' : w287700 P σ k j) (f : H.wt j ≠ 0) : i = k := H.one _ _ ((d.sj σ).w303202 r r' rfl) ((d.sj σ).w312908 r f)
theorem w894178 (r : w287700 P σ i j) (r' : w287700 P τ j k) (f : H.wt k ≠ 0) : w287700 P (τ.trans σ) i k := d.w535553 (by
  rw [← w589823, d.w801719 r' f, w768669, d.w801719 r ((d.sj τ).w312908 r' f), smul_smul])
theorem w349797 (r : w287700 P σ i j) (f : H.wt j ≠ 0) : w287700 P σ.symm j i := d.w535553 (c := (σ.symm ((P⁻¹ * P.map σ) i j))⁻¹) (by
  rw [← w225435 σ (P *ᵥ w779527 j), d.w801719 r f, w768669, inv_smul_smul₀ ((map_ne_zero _).2 r)])
theorem w094304 (e : P.map σ = P) : w287700 P σ j j := by simp [w287700, e, d.w384715]
theorem w011259 (a : w295602 D.n ℚ) : w833697 P (P⁻¹ *ᵥ v337716 (w729349 a)) := fun σ => by rw [d.w830936, ← LT.w962482]; exact LT.w127979 σ a
theorem w233545 (a : w833697 P x) (c : x ∈ w757551 H) (r : w287700 P σ i j) : σ (v599770 H j x) = v599770 H i x := by
  rw [← w899649 c, (d.sj σ).w536605 (w942573 σ c) r, d.inj ((d.w731930 σ x).symm.trans (a σ))]
theorem w936835 (a : w833697 P x) (r : w287700 P σ i j) (f : H.wt j ≠ 0) : S σ (P *ᵥ (x j • w779527 j)) = P *ᵥ (x i • w779527 i) := by
  obtain ⟨V, w⟩ := (d.sj σ).w454046
  rw [mulVec_smul, w768669, d.w801719 r f, smul_smul, mulVec_smul, ← congrFun (d.inj ((d.w731930 σ x).symm.trans (a σ))) i, mul_comm]
  exact congrArg (· • _) (Finset.sum_eq_single (f := fun b => (P⁻¹ * P.map σ) i b * σ (x b)) j (fun b _ u => mul_eq_zero_of_left (not_not.1 fun z => u
    (H.one _ _ ((w _ _ r).trans (w _ _ z).symm) f).symm) _) fun u => (u (Finset.mem_univ _)).elim).symm
theorem w038302 {y} (m : y ∈ w398963 𝔱) : star (v599770 H j (P⁻¹ *ᵥ v337716 y)) = -v599770 H j (P⁻¹ *ᵥ v337716 y) :=
  (LT.w313531 D.mem (w369817 ((w442634 _ _).trans ((M.w261691 d.w641148 _ (M.w318149 d.w641148.1.2.2) _ (M.w318149 m)).trans
    (funext fun _ => ofReal_zero.symm))))).1 d.w469138 (by
      conv_lhs => rw [← d.w830936 (v337716 y)]
      rw [← w532108, ← d.v858588, w440546 (d.w032096 (M.w318149 m)), mulVec_smul])
theorem w432728 (f : H.wt j ≠ 0) (e : H.wt j + H.wt k = 0) : w287700 P w391106 k j := by
  obtain ⟨i, r⟩ := d.w402764 w391106 j
  obtain ⟨y, m, -, u⟩ := v675756 d.σ
  have := M.w121806 (W := LinearMap.eqLocus (v599770 H k ∘ₗ P⁻¹.mulVecLin) (v599770 H i ∘ₗ P⁻¹.mulVecLin)) (fun t b => by
    have c := d.w032096 (M.w318149 (w663332 b))
    rw [LT.w962482]
    exact (w721448 d.σ c e).trans ((d.w038302 (w663332 b)).symm.trans (d.w233545 (d.w011259 t) c r))) ((d.w133764 y).2 m)
  rwa [H.one _ _ (u k i (by simpa only [LinearMap.mem_eqLocus, LinearMap.comp_apply, mulVecLin_apply, d.v836415] using this)) (v011509.w885192 e f)]
theorem w588738 : ∃ a ∈ 𝔱, ∀ o, H.wt o ≠ 0 → v599770 H o (P⁻¹ *ᵥ v337716 (w729349 a)) ≠ 0 := by
  obtain ⟨y, m, u, -⟩ := v675756 d.σ
  obtain ⟨a, b⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun o : {o // H.wt o ≠ 0} =>
    LinearMap.ker (((v599770 H o.1 ∘ₗ P⁻¹.mulVecLin).restrictScalars ℚ) ∘ₗ LT.w512442 _ ∘ₗ 𝔱.subtype)) fun o z => u o.1 o.2 (by
      have := M.w121806 (W := LinearMap.ker (v599770 H o.1 ∘ₗ P⁻¹.mulVecLin)) (fun t b => LinearMap.mem_ker.2 (LinearMap.congr_fun (LinearMap.ker_eq_top.1 z) ⟨t, b⟩ :)) ((d.w133764 y).2 m)
      simpa only [LinearMap.mem_ker, LinearMap.comp_apply, mulVecLin_apply, d.v836415] using this)
  exact ⟨a, a.2, fun o f z => b ⟨o, f⟩ (LinearMap.mem_ker.2 (show v599770 H o (P⁻¹ *ᵥ LT.w512442 _ a.1) = 0 by rwa [LT.w962482]))⟩
variable {s : Finset (Fin D.n)} {op m ν h}
theorem w059429 (w996693 : ∀ o, H.wt o ≠ 0 → ∃ W, w415322 D.L W ∧ P *ᵥ w779527 o ∈ W ∧ ∀ σ, (∃ o', ∃ c : ℂ, (o' = o ∨ H.wt o + H.wt o' = 0) ∧
      S σ (P *ᵥ w779527 o) = c • P *ᵥ w779527 o') ∨ ∀ z ∈ W, B D.L (S σ (P *ᵥ w779527 o)) z = 0) (r : w929075 H ∅ op m ν h) (f : H.wt k ≠ 0) :
    ∃ s, w929075 H s op m ν h ∧ k ∈ s ∧ ∀ a, (∃ o ∈ s, a = o ∨ a = op o) ↔ ∃ σ, w287700 P σ a k := by
  classical
  obtain ⟨ρ, r1, r2⟩ : ∃ ρ, v011509.w682062 H ⊤ ρ ∧ 0 < H.wt k ⬝ᵥ ρ := (v011509.w546576 d.σ k f (AddSubgroup.mem_top _)).lt_or_gt.elim
    (fun a => ⟨_, (v011509.w546576 d.σ).v480196, by rwa [dotProduct_neg, neg_pos]⟩) fun a => ⟨_, v011509.w546576 d.σ, a⟩
  have cl : ∀ a b, (∃ σ, w287700 P σ a k) → b = a ∨ b = op a → ∃ σ, w287700 P σ b k := fun a b ⟨σ, u⟩ e => e.elim (fun e => ⟨σ, e ▸ u⟩) fun e =>
    have g := (d.sj σ).w312908 u f
    ⟨_, d.w894178 (d.w432728 g (e ▸ (r.w255345 a g).w224517)) u f⟩
  have pm : ∀ a b, H.wt a ≠ 0 → b = a ∨ b = op a → H.wt b = H.wt a ∨ H.wt b = -H.wt a := fun a b g e =>
    e.imp (congrArg _) fun e : b = op a => e ▸ (r.w255345 a g).v480196
  refine ⟨Finset.univ.filter fun o => (∃ σ, w287700 P σ o k) ∧ 0 < H.wt o ⬝ᵥ ρ, ⟨r.σ, r.w255345, r.co, fun o u => v011509.w261365 (Finset.mem_filter.1 u).2.2.ne',
    fun o u o' u' ne a b v w986238 eb' => ?_⟩, by simpa [r2] using ⟨_, d.w094304 (σ := .refl ℂ) rfl⟩, fun a =>
      ⟨fun ⟨o, u, e⟩ => cl o a (Finset.mem_filter.1 u).2.1 e, fun ⟨σ, u⟩ => ?_⟩⟩
  · obtain ⟨-, u, p⟩ := Finset.mem_filter.1 u
    obtain ⟨-, u', p'⟩ := Finset.mem_filter.1 u'
    obtain ⟨σ, w026888⟩ := cl o a u w986238
    obtain ⟨τ, ub⟩ := cl o' b u' eb'
    have g := (d.sj τ).w312908 ub f
    have t := d.w894178 w026888 (d.w349797 ub f) g
    obtain ⟨W, w247127, w187560, w850106⟩ := w996693 b g
    rcases w850106 (τ.symm.trans σ) with ⟨c, z, e, w⟩ | w
    · obtain rfl := d.w344792 t (d.w535553 w) g
      have e' : H.wt a = H.wt b ∨ H.wt a = -H.wt b := e.imp (congrArg _) eq_neg_of_add_eq_zero_right
      refine (ne (H.one _ _ (Or.resolve_right (b := H.wt o = -H.wt o') ?_ fun q => ?_) (v011509.w261365 p.ne'))).elim
      · rcases pm _ _ (v011509.w261365 p.ne') w986238 with e1 | e1 <;> rcases pm _ _ (v011509.w261365 p'.ne') eb' with e2 | e2 <;>
          simpa [e1, e2, neg_eq_iff_eq_neg, or_comm] using e'
      · rw [q, neg_dotProduct] at p; omega
    · have := w _ (v365672 (P *ᵥ w779527 b) (P *ᵥ v) ▸ neg_mem (w247127 _ _ w187560))
      rw [d.w801719 t g, map_smul, LinearMap.smul_apply, ← d.v858588, ← d.v858588] at this
      exact d.inj (((smul_eq_zero.1 this).resolve_left t).trans (mulVec_zero _).symm)
  · have g := (d.sj σ).w312908 u f
    have c := r.w255345 a g
    rcases (r1 a g (AddSubgroup.mem_top _)).lt_or_gt with e | e
    · exact ⟨op a, Finset.mem_filter.2 ⟨Finset.mem_univ _, cl a _ ⟨σ, u⟩ (.inr rfl), by rwa [c.v480196, neg_dotProduct, neg_pos]⟩,
        .inr (H.one _ _ (by rw [(r.w255345 _ c.v314753).v480196, c.v480196, neg_neg]) g)⟩
    · exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨σ, u⟩, e⟩, .inl rfl⟩
variable (r : w929075 H s op m ν h)
include r
theorem w841834 {x₀ y : w295602 D.n ℂ} (a₀ : w833697 P x₀) (c : x₀ ∈ w757551 H) (a : w833697 P y) (u : o ∈ s) (u' : o' ∈ s) (e : w287700 P σ o' o ∨ w287700 P σ (op o') o) :
    S σ (P *ᵥ (v599770 H o x₀ • h o)) = P *ᵥ (v599770 H o' x₀ • h o') ∧
    S σ (P *ᵥ (y o • w779527 o + y (op o) • w779527 (op o))) = P *ᵥ (y o' • w779527 o' + y (op o') • w779527 (op o')) ∧
    σ (v599770 H o x₀) ^ 2 = v599770 H o' x₀ ^ 2 ∧ σ (m o / 2 * y o * y (op o)) = m o' / 2 * y o' * y (op o') := by
  have c0 := r.w255345 o (r.w022064 o u)
  have k : ∀ {a b μ ν' h'}, w129986 H a b μ ν' → v405338 H ν' h' → w287700 P σ a o → S σ (P *ᵥ (v599770 H o x₀ • h o)) = P *ᵥ (v599770 H a x₀ • h') ∧
      S σ (P *ᵥ (y o • w779527 o + y (op o) • w779527 (op o))) = P *ᵥ (y a • w779527 a + y b • w779527 b) ∧
      σ (v599770 H o x₀) ^ 2 = v599770 H a x₀ ^ 2 ∧ σ (m o / 2 * y o * y (op o)) = μ / 2 * y a * y b := fun {a' b μ ν' h'} c1 co e => by
    have w456038 : S σ (P *ᵥ h o) = P *ᵥ h' := by rw [d.w731930, w572886 d.σ (r.co o), (d.sj σ).v851782 e c1 c0 co (r.co o)]
    have w475049 := d.w936835 a e c0.v579514
    have w303567 := d.w936835 a ((d.sj σ).w224517 e c1.v579514 c1.w224517 c0.w224517) c0.v314753
    have w824431 := w474321 (L := D.L) σ (P *ᵥ (y o • w779527 o)) (P *ᵥ (y (op o) • w779527 (op o)))
    simp only [w475049, w303567, ← d.v858588 _ _, map_smul (B H.L), map_smul (B H.L _), LinearMap.smul_apply, r.w160708 u, w558299 d.σ c1 co, smul_smul] at w824431
    rw [mulVec_smul, w768669, w456038, ← mulVec_smul] at w824431
    have w353047 := congrArg (v599770 H a') (d.inj w824431)
    rw [map_smul, map_smul, co.2, c1.two] at w353047
    refine ⟨by rw [mulVec_smul, w768669, w456038, d.w233545 a₀ c e, mulVec_smul], by rw [mulVec_add, map_add, w475049, w303567, mulVec_add],
      by rw [d.w233545 a₀ c e], ?_⟩
    convert smul_left_injective ℂ (by norm_num) w353047 using 1
    exacts [congrArg _ (by ring), by ring]
  have c1 := r.w255345 o' (r.w022064 o' u')
  refine e.elim (k c1 (r.co o')) fun e => ?_
  have := k c1.symm (h' := -h o') ⟨neg_mem (r.co o').1, fun i => by rw [map_neg, (r.co o').2, dotProduct_neg, Int.cast_neg]⟩ e
  rwa [w721448 d.σ c c1.w224517, neg_smul_neg, neg_sq, add_comm (y (op o') • _), mul_right_comm _ (y (op o'))] at this
theorem w305471 {a₀} {y : w295602 D.n ℂ} (m₀ : a₀ ∈ 𝔱) (n₀ : ∀ o ∈ s, v599770 H o (P⁻¹ *ᵥ v337716 (w729349 a₀)) ≠ 0) (a : w833697 P y) : ∀ᶠ ε : ℝ in 𝓝 0,
    ∃ y₁ ∈ D.X, ∃ z : Fin D.n → ℂ, (∀ o ∈ s, z o ^ 2 = v599770 H o (P⁻¹ *ᵥ v337716 (w729349 a₀)) ^ 2 + ε ^ 2 * (m o / 2 * y o * y (op o))) ∧
      v337716 y₁ = P *ᵥ (P⁻¹ *ᵥ v337716 D.y₀ + ∑ o ∈ s, (v599770 H o (P⁻¹ *ᵥ v337716 D.y₀) / 2) •
        ((z o)⁻¹ • (v599770 H o (P⁻¹ *ᵥ v337716 (w729349 a₀)) • h o + (ε * y o) • w779527 o + (ε * y (op o)) • w779527 (op o)) - h o)) := by
  have c := d.w032096 (M.w318149 (w663332 m₀))
  have i0 := fun o => d.w038302 (j := o) (w663332 m₀)
  have w519931 := d.w011259 a₀
  generalize P⁻¹ *ᵥ v337716 (w729349 a₀) = x₀ at *
  have t := fun o u => d.w841834 r w519931 c a u u (.inr (d.w432728 (r.w022064 o u) (r.w255345 o (r.w022064 o u)).w224517))
  choose! K hK using fun o u => v029958 (t o u).1
  choose! R hR using fun o u => v029958 (t o u).2.1
  choose! w hw using fun o u => conj_eq_iff_real.1 (show starRingEnd ℂ (m o / 2 * y o * y (op o) / v599770 H o x₀ ^ 2) = _ by
    rw [map_div₀, map_pow]; exact congrArg₂ _ (t o u).2.2.2 (t o u).2.2.1)
  choose b hb using fun o => conj_eq_iff_real.1 (show starRingEnd ℂ (v599770 H o (P⁻¹ *ᵥ v337716 D.y₀) / v599770 H o x₀) = _ by
    rw [map_div₀, starRingEnd_apply, starRingEnd_apply, i0, d.w038302 d.w641148.1.2.2, neg_div_neg_eq])
  let f : ℝ → w295602 D.n ℝ := fun ε => D.y₀ + ∑ o ∈ s, (b o / 2) • ((√(1 + ε ^ 2 * w o))⁻¹ • (K o + ε • R o) - K o)
  have w085608 : f 0 = D.y₀ := by simp [f]
  have cf : ∀ ε, (∀ o, 0 < 1 + ε ^ 2 * w o) → ContinuousAt f ε := fun ε p => continuousAt_const.add (tendsto_finset_sum _ fun o _ => by
    have := (Real.sqrt_pos.2 (p o)).ne'
    exact show ContinuousAt (fun ε : ℝ => (b o / 2) • ((√(1 + ε ^ 2 * w o))⁻¹ • (K o + ε • R o) - K o)) ε by fun_prop (disch := assumption))
  have e1 : ∀ᶠ ε : ℝ in 𝓝 0, ∀ o, 0 < 1 + ε ^ 2 * w o := eventually_all.2 fun o =>
    ContinuousAt.eventually_lt continuousAt_const (by fun_prop) (by simp)
  have k : ∀ ε : ℝ, (∀ o, 0 < 1 + ε ^ 2 * w o) → (∀ o ∈ s, (v599770 H o x₀ * √(1 + ε ^ 2 * w o)) ^ 2 = v599770 H o x₀ ^ 2 + ε ^ 2 * (m o / 2 * y o * y (op o))) ∧
      v337716 (f ε) = P *ᵥ (P⁻¹ *ᵥ v337716 D.y₀ + ∑ o ∈ s, (v599770 H o (P⁻¹ *ᵥ v337716 D.y₀) / 2) •
        ((v599770 H o x₀ * √(1 + ε ^ 2 * w o))⁻¹ • (v599770 H o x₀ • h o + (ε * y o) • w779527 o + (ε * y (op o)) • w779527 (op o)) - h o)) := fun ε p =>
    ⟨fun o u => by
      rw [mul_pow, ← ofReal_pow, Real.sq_sqrt (p o).le, (div_eq_iff (pow_ne_zero 2 (n₀ o u))).1 (hw o u)]; push_cast; ring, by
      rw [mulVec_add, d.w830936, mulVec_sum, show v337716 (f ε) = v337716 D.y₀ + ∑ o ∈ s, (b o / 2 : ℂ) • ((√(1 + ε ^ 2 * w o) : ℂ)⁻¹ •
        (v337716 (K o) + (ε : ℂ) • v337716 (R o)) - v337716 (K o)) from funext fun i => by simp [f, v337716]]
      refine congrArg _ (Finset.sum_congr rfl fun o u => ?_)
      have := n₀ o u
      have : (√(1 + ε ^ 2 * w o) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (p o)).ne'
      simp only [hK o u, hR o u, (div_eq_iff (n₀ o u)).1 (hb o), mulVec_add, mulVec_sub, mulVec_smul]
      match_scalars <;> field_simp⟩
  obtain ⟨δ, δ0, e2⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and ((cf 0 fun o => by simp).eventually (w085608 ▸ E.w590302.w864904 D.mem)))
  refine eventually_of_mem (Metric.ball_mem_nhds 0 δ0) fun ε u => ⟨f ε, ?_, _, k ε (e2 ε u).1⟩
  refine ((convex_ball 0 δ).isPreconnected.image f fun ε u => (cf ε (e2 ε u).1).continuousWithinAt).subset_connectedComponentIn
    ⟨0, Metric.mem_ball_self δ0, w085608⟩ ?_ ⟨ε, u, rfl⟩
  rintro _ ⟨ε, u, rfl⟩
  obtain ⟨p, q⟩ := e2 ε u
  obtain ⟨g, g1, g2⟩ := r.w645499 (A := ⊤) (Ψ := Set.univ) (v599770 H · x₀) (ε * y ·) (fun o => v599770 H o x₀ * √(1 + ε ^ 2 * w o)) fun o v =>
    have := Real.sqrt_pos.2 (p o)
    ⟨trivial, trivial, mul_ne_zero (n₀ o v) (ofReal_ne_zero.2 this.ne'), by
      rw [← mul_add_one]; exact mul_ne_zero (n₀ o v) (by exact_mod_cast (add_pos this one_pos).ne'),
      ((k ε p).1 o v).trans (by ring), trivial, trivial⟩
  have w109143 := (w507285 d.σ).1.w667625 (w599672 (Λ := ⊤) g1)
  have lm := (d.v858588.mul (w842970.2 w109143.2)).mul (d.v858588.v308409 d.r)
  refine ⟨Matrix.map_injective ofReal_injective (show ofRealHom.mapMatrix _ = ofRealHom.mapMatrix _ from ?_), q⟩
  rw [map_pow, map_neg, show ofRealHom.mapMatrix (ad D.L ℝ (f ε)) = _ from (w108612 _).symm, (k ε p).2,
    ← g2 _ (d.w032096 (M.w318149 d.w641148.1.2.2)), mulVec_mulVec, mulVec_mulVec]
  refine ext_iff_mulVec.2 fun v => ?_
  obtain ⟨v, rfl⟩ := mulVec_surjective_iff_isUnit.2 ((d.un.mul w109143.1).mul (IsUnit.of_mul_eq_one _ d.w384715)) v
  simp only [pow_three, ← mulVec_mulVec _ (ad _ _ _), neg_mulVec, ← w532108, ← lm _ _, M.w915672, mulVec_neg]
end w558391
theorem v343061 {s op m ν h} (r : w929075 H s op m ν h) {P' : w427199 D.n ℂ} (a : w779333 H.L D.L P) (e : P * P' = 1) (ζ : Fin D.n → ℂˣ)
    (k : ∀ o ∈ s, ∃ o' ∈ s, ∃ ε : ℤˣ, S σ (P *ᵥ h o) = ((ε : ℤ) : ℂ) • P *ᵥ h o' ∧ σ (ζ o) = (ζ o' ^ (ε : ℤ)).1) :
    (P * diagonal (fun j => ((∏ o ∈ s, ζ o ^ (H.wt j ⬝ᵥ ν o) : ℂˣ) : ℂ)) * P').map σ =
      P * diagonal (fun j => ((∏ o ∈ s, ζ o ^ (H.wt j ⬝ᵥ ν o) : ℂˣ) : ℂ)) * P' := by
  choose! f f1 ε f2 w207706 using k
  have t : ∀ o ∈ s, ∀ i j, (P' * P.map σ) i j ≠ 0 → H.wt j ⬝ᵥ ν o = ε o * H.wt i ⬝ᵥ ν (f o) := fun o u i j z => Int.cast_injective (α := ℂ) (by
    have := w842970.1 ((a.v308409 e).mul (a.map σ)) (h o)
    rw [← mulVec_mulVec, ← w572886 (σ := σ) r.σ (r.co o), ← w768181, f2 o u, w572886 r.σ (r.co o), mulVec_smul, mulVec_mulVec, mul_eq_one_comm.1 e,
      one_mulVec, w758509, w654254 (r.co _).1, w654254 (r.co _).1, ← diagonal_smul] at this
    simpa only [(r.co _).2, Pi.smul_apply, smul_eq_mul, Int.cast_mul] using w748279.1 this i j z)
  have e' : P.map σ * P'.map σ = 1 := by rw [← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _)]
  have inj : ∀ o ∈ s, ∀ o' ∈ s, f o = f o' → o = o' := fun o u o' u' z => by_contra fun ne => by
    obtain ⟨i, b⟩ := v011509.w463425 (g := P' * P.map σ) (g' := P'.map σ * P) (by
      rw [mul_assoc, ← mul_assoc (P.map σ), e', one_mul, mul_eq_one_comm.1 e]) o
    have t1 := t o u i o b
    have t2 := t o' u' i o b
    rw [r.v580090 u u' ne, ← z] at t2
    rw [(r.w255345 o (r.w022064 o u)).two, (mul_eq_zero.1 t2.symm).resolve_left (ε o').ne_zero] at t1
    omega
  rw [Matrix.map_mul, Matrix.map_mul, diagonal_map (map_zero _), ← one_mul (P.map σ), ← e, mul_assoc P, mul_assoc P, w748279.2 fun i j z => ?_,
    mul_assoc, mul_assoc, mul_assoc, e', mul_one, mul_assoc]
  simp only [Units.coe_prod, map_prod]
  refine Finset.prod_bij (fun o _ => f o) f1 inj (fun b u => ?_) fun o u => ?_
  · obtain ⟨o, v, z⟩ := Finset.surj_on_of_inj_on_of_card_le (fun o _ => f o) f1 (fun o o' u u' => inj o u o' u') le_rfl b u
    exact ⟨o, v, z.symm⟩
  · rw [Units.val_zpow_eq_zpow_val, map_zpow₀, w207706 o u, ← Units.val_zpow_eq_zpow_val, ← _root_.zpow_mul, t o u i j z, ← mul_assoc,
      ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]

end w581521.w556393.w786757
