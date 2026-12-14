import P.M97743
import P.M04547
import P.M07551
import P.M28198

set_option autoImplicit false
noncomputable section
namespace w228282.w468798
open w810138 w810138.w468798
theorem _root_.w740358.v130188 {w568087 : ℕ} (r : w775258) (e : Ext) (go : w928204 w568087) : w306514 w568087 :=
  have w214391 : w640159 := r.w214391
  have w754126 : v193248 := r.w754126 e.w846345 e.w224723
  have w075461 : w648325 := r.w075461
  have w728376 : w673566 := r.w728376 e.hL2 e.w051665 e.w176739 e.w751528 e.w556812 e.w849527 e.w860498 e.w686387 w075461 w214391 w754126
  have w211875 : w028416 := r.w211875
  have w364472 : w850570 := r.w364472 e.w849527 e.w435004
  have w037865 : w275580 := r.w037865 e.w926483
  have w535257 : w424354 := r.w535257 e.w849527 e.w926483 w364472 w037865
  have w756160 : w158082 := r.w756160 e.w268695 e.w803316 e.w929742 e.w741362 e.w203289 e.w392273 e.w896231 w211875 w535257
  have w596268 : w613173 := r.w596268
  have w729574 : w659764 := r.w729574 e.w183395 e.w929742 e.w392273
  have w057518 : w231195 := r.w057518 e.w638498 e.hJ2 e.w849527
  have w238560 : w530718 := r.w238560 e.hJ1 e.hJ2 e.w846345 e.w221579
  have w376063 : w697855 := r.w376063 e.w176739 w238560
  have w019170 : w423427 := r.w019170 e.w224723 w075461 w754126 w057518 w376063 w756160
  have w733776 : w036453 := r.w733776 e.w450594 e.w403607 e.w026017 e.w617111
  have w550440 : w564311 := r.w550440 e.hL2 e.w051665 e.w176739 e.w849527 e.w950406 e.w224723 e.w860498 w754126 w733776
  have w108008 : w755621 := w169480 e.w849527 e.w950406 e.w595136
  have w910931 : w930417 := r.w910931 e.w595136 w596268
  w483430 go e.w224723 e.w860498 e.w030388 w754126 w728376 w019170 w733776 w550440 w108008 w910931 w729574
end w228282.w468798
namespace w740358
open MvPolynomial w056784 Filter
open w810138.w250134 (w418758)
variable {k : ℕ}
theorem w849291 (l : w228282.w326116) (h : ∀ g, w054713 k g (w228282.w642562.w603488 g)) : w978267 k := fun g => w054713.mono (h g) fun _ _ h r => (h r).imp fun _ h T k _ y p =>
  (h T k y p).elim fun N u => ⟨_, N, (w228282.w642562.w519241 l w228282.w642562.w643279 p.1).1, le_rfl, u⟩
theorem w074368 (h : w269973) (hk : 8 ≤ k) : w217989 k := fun g M l r => by
  obtain ⟨c, -, h⟩ := h g M (l.mono hk le_rfl) r (w299695.E 95 M + (g + r)) ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩
  refine ⟨c, fun A a => ⟨_, fun 𝔲 T T' k _ y y' s p p' => by
    simpa only [and_true, true_and] using h A a (_ + ⌈A⌉₊) (Nat.le_add_right _ _)
      ((Nat.le_ceil A).trans (Nat.cast_le.2 (Nat.le_add_left _ _))) 𝔲 T T' k y y' s p p'⟩⟩
theorem w351792 {σ : Type} (f : MvPolynomial σ ℤ) : ∀ᶠ b in atTop, w418758 f b (2 ^ b) := by
  have up : ∀ {P : ℕ → Prop}, (∀ᶠ b in atTop, P (b + 1)) → ∀ᶠ b in atTop, P b := fun h => by
    rwa [← map_add_atTop_eq_nat 1, eventually_map]
  induction f using MvPolynomial.induction_on with
  | C a =>
    filter_upwards [eventually_ge_atTop a.natAbs] with b hb t ρ h _
    have : |(a : ℝ)| ≤ 2 ^ b := by
      rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast hb.trans Nat.lt_two_pow_self.le
    simpa using this.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h))
  | add p q hp hq =>
    refine up ?_
    filter_upwards [hp, hq] with b hp hq t ρ h u
    have : 0 ≤ (2 : ℝ) ^ b * ρ ^ b := by positivity
    rw [map_add, pow_succ, pow_succ]
    nlinarith [norm_add_le (aeval t p) (aeval t q), hp t ρ h u, hq t ρ h u]
  | mul_X p i hp =>
    refine up ?_
    filter_upwards [hp] with b hp t ρ h u
    have : 0 ≤ (2 : ℝ) ^ b * ρ ^ b := by positivity
    rw [map_mul, aeval_X, norm_mul, pow_succ, pow_succ]
    nlinarith [mul_le_mul (hp t ρ h u) (u i) (norm_nonneg _) this]
theorem w440549 {g r M : ℕ} {𝔲 : w228282.Sub r} (D : w228282.v974137 g r M 𝔲) : ∀ᶠ R in atTop, w323743 D R := by
  obtain ⟨N, h⟩ := w228282.w556393.w498145 𝔲
  filter_upwards [eventually_ge_atTop (w299695.E 95 M), eventually_ge_atTop (g + r), eventually_ge_atTop D.n,
    eventually_all.2 fun i => eventually_ge_atTop (D.α i).degree, eventually_ge_atTop N] with R a b c d e
  exact ⟨⟨a, b⟩, c, d, h.trans (Submodule.span_mono fun _ ⟨a, B, b, c⟩ => ⟨a, B, fun i j => (b i j).trans (Nat.cast_le.2 e), c⟩)⟩
theorem w539633 (h : w134636) (hk : 7 ≤ k) : w683756 k := fun g M l r 𝔲 D μ _ 𝒢 hG => by
  let e := Fintype.equivFin μ
  obtain ⟨R, w785716, le, w603763⟩ := ((w440549 D).and ((eventually_ge_atTop (Fintype.card μ)).and
    ((eventually_all_finset 𝒢).2 fun F _ => w351792 (rename (Sum.map e id) F)))).exists
  refine ⟨w299695.E 30 R, fun k k₁ _ _ a V hV T hT y t a1 a2 a3 w560602 w531508 w142267 => ?_⟩
  have w951878 : V = v996760 (w228282.w982834 g r) D.θ (rename (Sum.map e id) '' 𝒢) fun i => (a (e.symm i) : ℂ) := by
    refine hV.trans (Set.ext fun p => and_congr_right fun _ => ?_)
    have : Sum.elim (fun i => (a (e.symm i) : ℂ)) (D.θ p) ∘ Sum.map e id = Sum.elim (fun i => (a i : ℂ)) (D.θ p) :=
      funext fun i => by cases i <;> simp
    exact (Set.forall_mem_image.trans (forall₂_congr fun F _ => by rw [aeval_rename, this])).symm
  have w766643 : w228282.w642562.ht (a ∘ e.symm) = w228282.w642562.ht a := congrArg (· / _) (e.symm.sum_comp fun i => Height.logHeight₁ (a i))
  refine w766643 ▸ h g M (l.mono hk le_rfl) r 𝔲 D R w785716 _ le _ ?_ k k₁ (a ∘ e.symm) T (w951878 ▸ hT) y t a1 a2 a3 w560602 (w951878 ▸ w531508) w142267
  rintro _ ⟨F, u, rfl⟩
  refine ⟨w603763 F u, (hG F u).imp fun n w d hd => ?_⟩
  obtain ⟨v, rfl, w573381⟩ := coeff_rename_ne_zero _ _ _ hd
  rw [← w w573381, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  exact Finsupp.sum_congr fun i _ => by cases i <;> rfl
end w740358
