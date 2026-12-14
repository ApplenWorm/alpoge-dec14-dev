module

public import P.M09709
import P.M17783

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace w357961.v767560.w449347
variable {X : Type*} [MetricSpace X] [v767560 X]

theorem w442789 {S : Set X} (ne : S.Nonempty) {x : X} {r : ℝ} (h : ∀ s ∈ S, dist s x ≤ r) :
    ∃ c, (∀ s ∈ S, dist s c ≤ r) ∧ (∀ e : X ≃ᵢ X, e '' S = S → e c = c) ∧ ∀ K, w248633 K → S ⊆ K → c ∈ K := by
  have : Nonempty X := ⟨x⟩
  have : Nonempty S := ne.to_subtype
  let f : X → ℝ := fun y => ⨆ s : S, dist (s : X) y ^ 2
  have hbdd : ∀ y, BddAbove (Set.range fun s : S => dist (s : X) y ^ 2) := fun y => ⟨(r + dist x y) ^ 2, by
    rintro _ ⟨s, rfl⟩
    exact pow_le_pow_left₀ dist_nonneg ((dist_triangle _ x y).trans (by linarith [h s s.2])) 2⟩
  have hle : ∀ y c, f y ≤ c ↔ ∀ s ∈ S, dist s y ^ 2 ≤ c := fun y c =>
    (ciSup_le_iff (hbdd y)).trans Subtype.forall
  have w112245 : ∀ y, ∀ s ∈ S, dist s y ^ 2 ≤ f y := fun y => (hle y _).1 le_rfl
  have hconv : w329227 f := fun y z t ht => (hle _ _).2 fun s hs => (w773463 y z s ht).trans (by
    linarith [mul_le_mul_of_nonneg_left (w112245 y s hs) (sub_nonneg.2 ht.2),
      mul_le_mul_of_nonneg_left (w112245 z s hs) ht.1])
  have hl : ∀ c, IsClosed {y | f y ≤ c} := fun c => by
    simp only [hle, Set.ofPred_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const
  obtain ⟨s₀, hs₀⟩ := ne
  obtain ⟨c, -, hc⟩ := hconv.v413367 w248633.v003294 hl fun y => (sq_nonneg _).trans (w112245 y s₀ hs₀)
  have huniq : ∀ y, f y ≤ f c → y = c := fun y hy =>
    (w481718 (by linarith [hc y trivial])).symm
  refine ⟨c, fun s hs => ?_, fun e he => huniq _ ((hle _ _).2 fun s hs => ?_), fun K hK hSK => ?_⟩
  · have hx : f x ≤ r ^ 2 := (hle _ _).2 fun s hs => pow_le_pow_left₀ dist_nonneg (h s hs) 2
    refine (pow_le_pow_iff_left₀ dist_nonneg (dist_nonneg.trans (h s hs)) two_ne_zero).1 ?_
    linarith [w112245 c s hs, hc x trivial, sq_nonneg (dist c x)]
  · rw [← he] at hs
    obtain ⟨s', hs', rfl⟩ := hs
    rw [e.dist_eq]
    exact w112245 c s' hs'
  · have hp : proj K c = c := huniq _ ((hle _ _).2 fun s hs => by
      have := (w158376 hK c).2 s (hSK hs)
      rw [dist_comm c s, dist_comm (proj K c) s] at this
      linarith [w112245 c s hs, sq_nonneg (dist c (proj K c))])
    rw [← hp]
    exact w441289 hK c

variable {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X]

theorem w545414 {K : Set X} (hK : w248633 K) (x : X) (r : ℝ) (hx : ∀ g : G, g • x ∈ K)
    (h : ∀ g : G, dist (g • x) x ≤ r) : ∃ p ∈ K, (∀ g : G, g • p = p) ∧ dist p x ≤ r := by
  obtain ⟨c, hr, hfix, hmem⟩ := w442789 (S := MulAction.orbit G x) (MulAction.nonempty_orbit x) (x := x)
    (r := r) (by rintro _ ⟨g, rfl⟩; exact h g)
  refine ⟨c, hmem K hK (by rintro _ ⟨g, rfl⟩; exact hx g), fun g => ?_, ?_⟩
  · exact hfix (IsometryEquiv.constSMul g) (MulAction.smul_orbit g x)
  · rw [dist_comm]
    exact hr x (MulAction.mem_orbit_self x)

theorem w928693 (x : X) (r : ℝ) (h : ∀ g : G, dist (g • x) x ≤ r) :
    ∃ p, (∀ g : G, g • p = p) ∧ dist p x ≤ r := by
  have : Nonempty X := ⟨x⟩
  obtain ⟨p, -, hp⟩ := w545414 w248633.v003294 x r (fun _ => trivial) h
  exact ⟨p, hp⟩

theorem w642648 (h : (MulAction.fixedPoints G X).Nonempty) : w248633 (MulAction.fixedPoints G X) := by
  refine ⟨?_, fun x hx y hy t ht g => w894486 (isometry_smul X g) isometry_id x (hx g) y (hy g) t ht, h⟩
  have : MulAction.fixedPoints G X = ⋂ g : G, {x | g • x = x} := by
    ext x
    simp [MulAction.mem_fixedPoints]
  rw [this]
  exact isClosed_iInter fun g => isClosed_eq (isometry_smul X g).continuous continuous_id

theorem w304316 [Nonempty X] [Fintype G] (y : X) :
    w831868 Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y) =
      proj (MulAction.fixedPoints G X) y := by
  have hcard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h0 : ∀ g ∈ (Finset.univ : Finset G), (0:ℝ) ≤ 1 / Fintype.card G := fun _ _ => by positivity
  have h1 : ∑ _g : G, (1 / Fintype.card G : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hcard]
  set b := w831868 Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y) with hb
  have hfix : b ∈ MulAction.fixedPoints G X := fun g => by
    have hm := w864220 Finset.univ _ (fun k : G => k • y) h0 h1 (isometry_smul X g)
    have he := w847686 Finset.univ _ (fun k : G => k • y) h0 h1 Finset.univ (Equiv.mulLeft g) (by simp)
    simp only [Equiv.coe_mulLeft, mul_smul] at he
    exact hm.trans he
  have hF : w248633 (MulAction.fixedPoints G X) := w642648 ⟨b, hfix⟩
  have hsum : ∀ z ∈ MulAction.fixedPoints G X,
      ∑ g : G, (1 / Fintype.card G : ℝ) * dist z (g • y) ^ 2 = dist y z ^ 2 := fun z hz => by
    have hd : ∀ g : G, dist z (g • y) = dist y z := fun g => by
      conv_lhs => rw [← hz g]
      rw [dist_smul, dist_comm]
    simp only [hd]
    rw [← Finset.sum_mul, h1, one_mul]
  refine w024543 hF hfix ((pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_)
  rw [← hsum b hfix, ← hsum _ (w441289 hF y)]
  exact w074484 Finset.univ _ (fun g : G => g • y) h0 h1 _

end w357961.v767560.w449347
