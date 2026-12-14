import P.M79426
import P.M91764

set_option autoImplicit false
noncomputable section
namespace w581521.H.E
open Matrix Complex MvPolynomial w581521.w063846 Filter Topology
open w810138.w250134 (w455416 w377109 v436134 val w059768 w357067 w418758 v827334 v405171 v795985)
open w810138.w527224 (v074912 w965520 w617739 w364621 v132272 w849500 w383030 v166931 w046834 v163401 v132842 w892296 w377019 w840114)
open w810138.w468798 (v017302)
open w810138.F (v343061)
open w581521.v783488 (w207321 w052118 v996760 w925139 w468274 w177209 w467740 w541248)
open w810138.w527224.R (w671177 w643466 w521342 w665481 w984732 w266338 v254817 w587188)
open w810138.w994896 (w714227 w958366)

section
variable {n : ℕ} {r : ℝ} {y : Fin n → ℂ} {u₀ : ℂ} {O : ValuationSubring ℂ} {f f' : ℂ → ℂ}
theorem w525820 {κ : Type} {F : ℂ → κ → ℂ} (h : ∀ k, w849500 r y (F · k)) (P : MvPolynomial κ ℤ) :
    w849500 r y fun u => aeval (F u) P := by
  refine w671177.2 ⟨?_, fun u hu => w810138.w250134.w713358 _ (fun k => (w671177.1 (h k)).2 u hu) P⟩
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [aeval_C] using analyticOnNhd_const
  | add p q a b => simp only [map_add]; exact a.add b
  | mul_X p k a => simp only [map_mul, aeval_X]; exact a.mul (h k).1
theorem w374281 (e : ℤ) {u : ℂ} (h : u ∈ v017302) : u + e ∈ v017302 := by simpa [v017302] using h
theorem w936574 (h : w849500 r y f) (e : ℤ) : w849500 r y fun u => f (u + e) := w671177.2
  ⟨fun u hu => AnalyticAt.comp (g := f) (h.1 _ (w374281 e hu)) (by fun_prop), fun u hu => by
    have := (w671177.1 h).2 _ (w374281 e hu)
    rwa [show w617739 r y (u + e) = w617739 r y u by unfold w617739; rw [w810138.w994896.w001669 e rfl]] at this⟩
theorem w425639 {q : ℚ} (h : w383030 f q) : ∀ᶠ u in comap im atTop, f u ≠ 0 :=
  let ⟨_, a, b⟩ := h; (b.eventually_ne a).mono fun _ k => left_ne_zero_of_mul k

variable (pu : w840114) (o : v166931 r y u₀ O) (h : w849500 r y f)
include pu o h
theorem w129919 {c : ℂ} (z : Tendsto (fun t : ℝ => f (t * I)) atTop (𝓝 c)) : O.valuation (f u₀) < 1 ↔ c = 0 := by
  refine ⟨fun a => ?_, fun a => w587188 pu o h (a ▸ z)⟩
  by_cases h0 : f u₀ = 0
  · exact tendsto_nhds_unique_of_eventuallyEq z tendsto_const_nhds ((w984732.eventually w266338).mono fun _ => o.2.1 f h h0 _)
  obtain ⟨q, -, b⟩ := pu _ r y f h ⟨u₀, o.1, h0⟩
  exact tendsto_nhds_unique z (w665481 b (not_le.1 fun k => a.not_ge
    ((map_one _).ge.trans ((o.2.2 _ _ _ _ (w377019 r y).1 h (w377019 r y).2 b).2 k))))
theorem w584159 (h0 : f u₀ ≠ 0) : ∀ᶠ u in comap im atTop, f u ≠ 0 := let ⟨_, _, b⟩ := pu _ r y f h ⟨u₀, o.1, h0⟩; w425639 b
variable (h' : w849500 r y f') (h0 : f' u₀ ≠ 0)
include h' h0
theorem conv (l : O.valuation (f u₀) ≤ O.valuation (f' u₀)) :
    ∃ c, Tendsto (fun u => f u / f' u) (comap im atTop) (𝓝 c) := by
  by_cases h1 : f u₀ = 0
  · exact ⟨0, tendsto_const_nhds.congr' (w266338.mono fun u k => by simp [o.2.1 f h h1 u k])⟩
  obtain ⟨q, -, a⟩ := pu _ r y f h ⟨u₀, o.1, h1⟩
  obtain ⟨q', -, a'⟩ := pu _ r y f' h' ⟨u₀, o.1, h0⟩
  obtain ⟨s, rfl, s0⟩ : ∃ s, q = q' + s ∧ 0 ≤ s :=
    ⟨_, (add_sub_cancel _ _).symm, sub_nonneg.2 ((o.2.2 _ _ _ _ h h' a a').1 l)⟩
  obtain ⟨c, e⟩ : ∃ c, Tendsto (fun u => w810138.ex (s * u)) (comap im atTop) (𝓝 c) := by
    rcases s0.eq_or_lt with rfl | s0
    · exact ⟨w810138.ex 0, by simpa only [Rat.cast_zero, zero_mul] using tendsto_const_nhds⟩
    refine ⟨0, tendsto_zero_iff_norm_tendsto_zero.2 ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_comap.const_mul_atTop (r := 2 * Real.pi * s) (by positivity))).congr fun t => ?_)⟩
    simp [w810138.w994896.w023310, mul_assoc]
  obtain ⟨_, -, a⟩ := a
  obtain ⟨_, b, a'⟩ := a'
  refine ⟨_, ((a.mul e).div a' b).congr fun u => ?_⟩
  rw [Pi.div_apply, Rat.cast_add, add_mul, w958366, ← div_div, div_mul_cancel₀ _ (w714227 _), div_div_div_cancel_right₀ (w714227 _)]
theorem w840543 (z : Tendsto (fun u => f u / f' u) (comap im atTop) (𝓝 0)) : O.valuation (f u₀ / f' u₀) < 1 := by
  rw [map_div₀, div_lt_one₀ (O.valuation.pos_iff.2 h0)]
  by_contra! l
  have h1 := O.valuation.pos_iff.1 ((O.valuation.pos_iff.2 h0).trans_le l)
  obtain ⟨c, a⟩ := conv pu o h' h h1 l
  have := v254817
  exact zero_ne_one ((zero_mul c).symm.trans (tendsto_nhds_unique_of_eventuallyEq (z.mul a) tendsto_const_nhds
    (((w584159 pu o h h1).and (w584159 pu o h' h0)).mono fun u k => (div_mul_div_cancel₀ k.2).trans (div_self k.1))))
omit h0 in
theorem shift (e : ℤ) : (f u₀ = 0 ↔ f (u₀ + e) = 0) ∧
    (f u₀ / f' u₀ ∈ O → O.valuation (f (u₀ + e) / f' (u₀ + e) - f u₀ / f' u₀) < 1) := by
  have z : ∀ {f}, w849500 r y f → (f u₀ = 0 ↔ f (u₀ + e) = 0) := fun h => ⟨fun a => o.2.1 _ h a _ (w374281 e o.1),
    fun a => by simpa using o.2.1 _ (w936574 h e) a _ (w374281 (-e) o.1)⟩
  refine ⟨z h, fun a => ?_⟩
  by_cases h0 : f' u₀ = 0
  · simp [h0, (z h').1 h0]
  have h1 := mt (z h').2 h0
  obtain ⟨c, b⟩ := conv pu o h h' h0 (by rwa [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (O.valuation.pos_iff.2 h0)] at a)
  have := (b.comp (show Tendsto (· + (e : ℂ)) (comap im atTop) (comap im atTop) from tendsto_comap_iff.2
    (tendsto_comap.congr fun u => by simp))).sub b
  rw [sub_self c] at this
  rw [div_sub_div _ _ h1 h0]
  refine (w840543 pu o (w521342 (w643466 (w936574 h e) h') (w643466 (w936574 h' e) h)) (w643466 (w936574 h' e) h')
    (mul_ne_zero h1 h0) (this.congr' ?_) :)
  filter_upwards [w584159 pu o (w936574 h' e) h1, w584159 pu o h' h0] with u k k' using div_sub_div (f (u + e)) (f u) k k'
end

theorem w317477 {n l : ℕ} (hl : l.Prime) {A : w427199 n ℤ} (h : IsNilpotent (A - 1)) : ∃ k, w293067 l A ^ l ^ k = 1 := by
  obtain ⟨k, e⟩ := h.map (Int.castRingHom (ZMod l)).mapMatrix
  have := Fact.mk hl
  rcases n with _ | n
  · exact ⟨0, Subsingleton.elim _ _⟩
  replace e := pow_eq_zero_of_le (Nat.lt_pow_self hl.one_lt).le e
  rw [map_sub, map_one, sub_pow_char_pow_of_commute _ _ (Commute.one_right _), one_pow, sub_eq_zero] at e
  exact ⟨k, e⟩

theorem w473494 (hX : v568754.w444342) (pu : w840114) : w505611 := by
  refine fun D C ζ _ m n _ => ⟨0, fun L _ _ _ I T ξ Y J g R 𝒮 Γ r y β e M γ κ u₀ O m₀ l Y' Λ v v' h B o lp w443008 nil li => ?_⟩
  have w465623 := w032137 hX h B Λ
  rw [show (fun j => Λ.U I.c₀ (R.pt j (w468274 γ.1 (β u₀)).1)) = _ from funext (w951645 h (B.2 _ o.1) γ.1)]
  intro U
  cases t : I.t
  · refine ⟨nofun, fun p => ?_⟩
    have k := w443008 _ (w374281 (-e) o.1)
    rw [show u₀ + (-e : ℤ) + e = u₀ by simp] at k
    obtain ⟨E, a, b⟩ := p (Λ.ι (R.ρ false (γ * M * γ.1⁻¹))) fun P Q => by
      have F := w525820 (F := fun u => Sum.elim (β u).2 (Λ.w731930 (Λ.ι (R.ρ false γ))⁻¹ (Λ.U I.c₀ (R.pt false (β u).1))))
        (Sum.forall.2 ⟨w602113 h B, fun a => w465623 _ _⟩)
      have := shift pu o (F P) (F Q) (-e)
      rwa [show (β (u₀ + _)).2 = _ from (congrArg Prod.snd k).symm, show Λ.w731930 _ (Λ.U I.c₀ (R.pt false (β (u₀ + _)).1)) =
        Λ.w731930 (Λ.ι (R.ρ false (γ * M * γ.1⁻¹))) (U false) from funext fun a => .symm ((congrFun ((congrArg
          (fun q : v996760 g (Fin m) => Λ.U I.c₀ (R.pt false q.1)) k).trans (w951645 h (B.2 _ (w374281 (-e) o.1)) M false)) _).trans
            (by simp [w046264.w731930]))] at this
    obtain ⟨k, c⟩ := w317477 lp nil
    obtain ⟨i, c⟩ := exists_pow_eq_self_of_coprime (((lp.coprime_iff_not_dvd.2 a).symm.pow_right k).coprime_dvd_right
      (orderOf_dvd_of_pow_eq_one (x := Λ.red (Λ.ι (R.ρ false (γ * M * γ.1⁻¹)))) (by
        rw [← map_pow, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, conj_pow, map_mul, map_mul, map_pow, Λ.w499190 (R.ρ false M),
          c, mul_one, ← map_mul, mul_inv_cancel, map_one])))
    exact (congrArg (Commute · v) (c.trans (Λ.w499190 _))).mp (b.pow_left i)
  obtain ⟨b, w277002, w747348, w583709⟩ := li t
  have lm : ∀ {j b}, w977758 D (fun u => R.pt j (β u).1) b → C.θ 3 b I.c₀ ≠ 0 → ∀ a, Tendsto (fun t : ℝ =>
      Λ.U I.c₀ (R.pt j (β (t * Complex.I)).1) a) atTop (𝓝 (Λ.U I.c₀ b a)) := fun k z a =>
    (w670704 hX h B k (Λ.w499379 a)).div ((w670704 hX h B k ((v381367 C).w499379 _)).pow _) (pow_ne_zero _ z)
  have key : ∀ g, v667774 Λ U O g ↔ g = Λ.ι (R.ρ true γ * κ * (R.ρ false γ)⁻¹) := fun g => by
    refine (forall_congr' fun a => w129919 pu o (w521342 (w465623 false _) (w465623 true _))
      ((lm w747348 w277002 _).sub (lm w583709 (w810182 κ w747348.1 w277002).1 _))).trans ?_
    rw [w871921 κ w747348.1 w277002, map_mul, map_mul, map_inv, mul_assoc, ← inv_mul_eq_iff_eq_mul, ← inv_mul_eq_iff_eq_mul, eq_comm]
    exact ⟨fun k => Subtype.ext (Equiv.ext fun ω => Λ.sep b w747348.1 _ _ fun a => (div_left_inj' (pow_ne_zero _ w277002)).1
      (sub_eq_zero.1 (k (a, ω)))), fun k a => sub_eq_zero.2 (congrArg (Λ.w731930 · (Λ.U I.c₀ b) a) k)⟩
  exact ⟨fun _ => ⟨_, (key _).2 rfl⟩, fun ⟨g, a, b⟩ => by rwa [(key g).1 a, Λ.w499190] at b⟩

end w581521.H.E
