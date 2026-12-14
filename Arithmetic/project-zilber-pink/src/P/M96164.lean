module

public import P.M09709
import P.M17783

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace w357961.v767560.w449347
variable {X : Type*} [MetricSpace X] [v767560 X]

private theorem w187252 {S : Set X} {x : X} {r : ℝ} (h : ∀ s ∈ S, dist s x ≤ r) (y : X) :
    BddAbove (Set.range fun s : S => dist (s : X) y ^ 2) := by
  refine ⟨(r + dist x y) ^ 2, ?_⟩
  rintro _ ⟨s, rfl⟩
  exact pow_le_pow_left₀ dist_nonneg (by linarith [dist_triangle (s : X) x y, h s s.2]) 2

theorem w442789 {S : Set X} (ne : S.Nonempty) {x : X} {r : ℝ} (h : ∀ s ∈ S, dist s x ≤ r) :
    ∃ c, (∀ s ∈ S, dist s c ≤ r) ∧ (∀ e : X ≃ᵢ X, e '' S = S → e c = c) ∧
      ∀ K, w248633 K → S ⊆ K → c ∈ K := by
  obtain ⟨x0, hx0⟩ := ne
  have : Nonempty X := ⟨x⟩
  have : Nonempty S := ⟨⟨x0, hx0⟩⟩
  set f : X → ℝ := fun y => ⨆ s : S, dist (s : X) y ^ 2
  have w246753 : ∀ y, ∀ s ∈ S, dist s y ^ 2 ≤ f y := fun y s hs => le_ciSup (w187252 h y) ⟨s, hs⟩
  have w079639 : ∀ y a, (∀ s ∈ S, dist s y ^ 2 ≤ a) → f y ≤ a := fun y a ha =>
    ciSup_le fun s => ha s s.2
  have sc : w329227 f := fun y z t ht => w079639 _ _ fun s hs => by
    nlinarith [w773463 y z s ht, w246753 y s hs, w246753 z s hs, ht.1, ht.2]
  have cl : ∀ a, IsClosed {y | f y ≤ a} := fun a => by
    simp only [f, fun y => ciSup_le_iff (a := a) (w187252 h y), Set.ofPred_forall]
    exact isClosed_iInter fun s => isClosed_le (by fun_prop) continuous_const
  have w085608 : ∀ y, 0 ≤ f y := fun y => Real.iSup_nonneg fun s => sq_nonneg _
  obtain ⟨c, -, hc⟩ := w329227.v413367 w248633.v003294 sc cl w085608
  have w213938 : ∀ y, f y ≤ f c → c = y := fun y hy =>
    w481718 (by linarith [hc y trivial])
  refine ⟨c, fun s hs => ?_, fun e he => (w213938 _ (w079639 _ _ fun s hs => ?_)).symm,
    fun K hK hSK => ?_⟩
  · have hx : f x ≤ r ^ 2 := w079639 x _ fun s hs => pow_le_pow_left₀ dist_nonneg (h s hs) 2
    nlinarith [w246753 c s hs, hc x trivial, sq_nonneg (dist c x), dist_nonneg (x := s) (y := c),
      dist_nonneg.trans (h x0 hx0)]
  · obtain ⟨s', hs', rfl⟩ : s ∈ e '' S := by rwa [he]
    simpa [e.dist_eq] using w246753 c s' hs'
  · obtain ⟨hp, w859421⟩ := w158376 hK c
    refine w213938 _ (w079639 _ _ fun s hs => ?_) ▸ hp
    have := w246753 c s hs
    rw [dist_comm] at this ⊢
    linarith [w859421 s (hSK hs), sq_nonneg (dist c (proj K c))]

variable {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X]

theorem w545414 {K : Set X} (hK : w248633 K) (x : X) (r : ℝ) (hx : ∀ g : G, g • x ∈ K)
    (h : ∀ g : G, dist (g • x) x ≤ r) : ∃ p ∈ K, (∀ g : G, g • p = p) ∧ dist p x ≤ r := by
  obtain ⟨c, hd, hfix, hc⟩ := w442789 (S := Set.range fun g : G => g • x)
    ⟨x, 1, one_smul G x⟩ (x := x) (r := r) (by rintro _ ⟨g, rfl⟩; exact h g)
  refine ⟨c, hc K hK (by rintro _ ⟨g, rfl⟩; exact hx g),
    fun g => hfix (IsometryEquiv.constSMul g) ?_, ?_⟩
  · exact MulAction.smul_orbit g x
  · simpa [dist_comm] using hd x ⟨1, one_smul G x⟩

theorem w928693 (x : X) (r : ℝ) (h : ∀ g : G, dist (g • x) x ≤ r) :
    ∃ p, (∀ g : G, g • p = p) ∧ dist p x ≤ r := by
  have : Nonempty X := ⟨x⟩
  obtain ⟨p, -, hp, hd⟩ := w545414 (G := G) w248633.v003294 x r (fun _ => trivial) h
  exact ⟨p, hp, hd⟩

theorem w642648 (h : (MulAction.fixedPoints G X).Nonempty) :
    w248633 (MulAction.fixedPoints G X) where
  closed := by
    simp only [MulAction.fixedPoints, Set.ofPred_forall]
    exact isClosed_iInter fun g => isClosed_eq (continuous_const_smul g) continuous_id
  convex x hx y hy t ht := MulAction.mem_fixedPoints.mpr fun g => by
    rw [w773943 g x y ht, MulAction.mem_fixedPoints.mp hx g, MulAction.mem_fixedPoints.mp hy g]
  ne := h

theorem w304316 [Nonempty X] [Fintype G] (y : X) :
    w831868 Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y) =
      proj (MulAction.fixedPoints G X) y := by
  have hn : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h0 : ∀ g ∈ (Finset.univ : Finset G), 0 ≤ (1 / Fintype.card G : ℝ) :=
    fun _ _ => by positivity
  have h1 : ∑ _g : G, (1 / Fintype.card G : ℝ) = 1 := by simp [hn]
  have hm := w074484 Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y) h0 h1
    (proj (MulAction.fixedPoints G X) y)
  set b := w831868 Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y)
  have hfix : b ∈ MulAction.fixedPoints G X := MulAction.mem_fixedPoints.mpr fun g => by
    have he := w847686 Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y)
      h0 h1 Finset.univ (Equiv.mulLeft g) (by simp)
    simp only [Equiv.coe_mulLeft, mul_smul] at he
    exact (w864220 Finset.univ _ (fun g => g • y) h0 h1 (isometry_smul X g)).trans he
  have hF := w642648 ⟨b, hfix⟩
  have avg : ∀ p ∈ MulAction.fixedPoints G X,
      ∑ g : G, (1 / Fintype.card G : ℝ) * dist p (g • y) ^ 2 = dist p y ^ 2 := fun p hp => by
    have hg : ∀ g : G, dist p (g • y) = dist p y := fun g => by
      rw [← dist_smul g p y, MulAction.mem_fixedPoints.mp hp g]
    simp [hg, hn]
  rw [avg b hfix, avg _ (w441289 hF y)] at hm
  refine w024543 hF hfix ?_
  rw [dist_comm y b, dist_comm y]
  exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).mp hm

end w357961.v767560.w449347
