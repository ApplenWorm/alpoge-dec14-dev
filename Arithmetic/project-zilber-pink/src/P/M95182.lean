module
public import P.M32238
public import P.M35738

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace w357961
open w903466 v767560
namespace w010284
variable {A : v746865} (d : v622112 A) (ν : A.v001272) {B : ℕ} (c : Nat.Primes → Fin B) {a : ℝ} {y z : A.M.F}

def move (g : w354531 v642603) : A.v001272 :=
  ⟨ν.supp, fun ℓ => g • ν.n ℓ, fun ℓ => (A.w713460 ℓ g _).1.trans (ν.w907786 ℓ)⟩
def v804236 (s : Finset (Fin B)) : A.v001272 := ⟨ν.supp.filter fun ℓ => c ℓ ∈ s, ν.n, ν.w907786⟩
def size (i : Fin B) : ℝ := ∑ ℓ ∈ ν.supp with c ℓ = i, dist (ν.n ℓ) v887503.o * Real.log ℓ

theorem w964042 (ℓ : Nat.Primes) : 0 ≤ Real.log ℓ := Real.log_natCast_nonneg _

theorem w065116 (i : Fin B) : 0 ≤ size ν c i :=
  Finset.sum_nonneg fun ℓ _ => mul_nonneg dist_nonneg (w964042 ℓ)

theorem w356434 (g : w354531 v642603) (i : Fin B) : size (move ν g) c i = size ν c i := by
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  show dist (g • ν.n ℓ) v887503.o * _ = _
  conv_lhs => rw [← (A.w713460 ℓ g (ν.n ℓ)).2]
  rw [_root_.dist_smul]

theorem w291344 : v804236 ν c .univ = ν := by
  cases ν
  simp [v804236]

theorem w653658 (g : w354531 v642603) (hy : A.w152852 y) : d.w664959 (move ν g) (A.tow058570.v481252 g y) = d.w664959 ν y := by
  simp only [v622112.w664959, move, d.w316874 g hy, (A.w504797 _ g y y _).2]

theorem w729208 {g : w354531 v642603} (h : ∀ ℓ ∈ ν.supp, g • ν.n ℓ = ν.n ℓ) (hy : A.w152852 y) :
    d.w664959 ν (A.tow058570.v481252 g y) = d.w664959 ν y := by
  simp only [v622112.w664959, d.w316874 g hy]
  refine congrArg (d.D y - ·) (Finset.sum_congr rfl fun ℓ hℓ => ?_)
  conv_lhs => rw [← h ℓ hℓ]
  rw [(A.w504797 ℓ g y y _).2]

theorem w124233 (g : w354531 v642603) {δ R : ℝ} (h : w510657 y δ R) : w510657 (A.tow058570.v481252 g y) δ R := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [A.tow058570.w372066, A.tow058570.w372066, h1 a]
  · rw [A.tow058570.w372066, h2]
    exact v747052.Hom.w922136 _
  · rw [A.tow058570.w372066, h3 a ha]
    exact v747052.Hom.w696044 _

theorem w506150 (g : w354531 v642603) (y : A.M.F) : (A.tow058570.v481252 g y).w219048 = A.tow058570.v481252 g y.w219048 := by
  show (A.tow058570.v481252 g y).v933416 (-(A.tow058570.v481252 g y).v463997) = _
  rw [A.tow058570.w882102, ← A.tow058570.w136304]
  rfl

theorem w225110 (g : w354531 v642603) (y : A.M.F) : w225675 (A.tow058570.v481252 g y).w219048 = w225675 y.w219048 := by
  rw [w506150]
  show dist _ 0 = dist _ 0
  conv_lhs => rw [← A.tow058570.w396783 g]
  exact (A.tow058570.w342734 g).dist_eq _ _

theorem w031179 (ℓ : Nat.Primes) (y z : A.M.F) :
    (A.pl ℓ).b y (ν.n ℓ) - (A.pl ℓ).b z (ν.n ℓ) ≤ dist y.w219048 z.w219048 * dist (ν.n ℓ) v887503.o := by
  have h := ((A.pl ℓ).w453492 y z).2.2.2.2 (ν.n ℓ) v887503.o (ν.w907786 ℓ) (A.pl ℓ).w464316
  rw [(A.pl ℓ).w206923, (A.pl ℓ).w206923, sub_self, sub_zero] at h
  exact le_of_abs_le h

theorem w481556 (ha : ∀ i, size ν c i ≤ a) (s : Finset (Fin B)) (hy : A.w152852 y) :
    -d.w664959 (v804236 ν c s) y ≤ B * a * w225675 y.w219048 := by
  have tot : ∑ ℓ ∈ ν.supp, dist (ν.n ℓ) v887503.o * Real.log ℓ ≤ B * a := by
    rw [← Finset.sum_fiberwise ν.supp c]
    exact (Finset.sum_le_sum fun i _ => (ha i : size ν c i ≤ a)).trans (by simp)
  have w038678 : ∀ ℓ ∈ (v804236 ν c s).supp, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ) ≤
      w225675 y.w219048 * (dist (ν.n ℓ) v887503.o * Real.log ℓ) := fun ℓ _ => by
    nlinarith [le_of_abs_le ((A.pl ℓ).w459121 y (ν.n ℓ)), w964042 ℓ]
  have sub : ∑ ℓ ∈ (v804236 ν c s).supp, dist (ν.n ℓ) v887503.o * Real.log ℓ ≤ B * a :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun ℓ _ _ => mul_nonneg dist_nonneg (w964042 ℓ)).trans tot
  have := Finset.sum_le_sum w038678
  rw [← Finset.mul_sum] at this
  simp only [v622112.w664959, v804236] at *
  nlinarith [d.w285291 hy, w603083 y.w219048]

theorem w425965 (Λ : ℝ) (i : Fin B) (y : A.M.F) :
    v034202 d (v804236 ν c .univ) Λ y - v034202 d (v804236 ν c (Finset.univ.erase i)) Λ y =
      ∑ ℓ ∈ ν.supp with c ℓ = i, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ) := by
  simp only [v034202, v622112.w664959, v804236, Finset.mem_univ, Finset.filter_true_of_mem fun _ _ => trivial,
    Finset.mem_erase, and_true]
  rw [← Finset.sum_filter_add_sum_filter_not ν.supp (fun ℓ => c ℓ = i)]
  ring

theorem w651316 (ha : ∀ i, size ν c i ≤ a) (Λ : ℝ) (i : Fin B) (y z : A.M.F) :
    (v034202 d (v804236 ν c .univ) Λ y - v034202 d (v804236 ν c (Finset.univ.erase i)) Λ y) -
      (v034202 d (v804236 ν c .univ) Λ z - v034202 d (v804236 ν c (Finset.univ.erase i)) Λ z) ≤ a * dist y.w219048 z.w219048 := by
  rw [w425965, w425965, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ ℓ ∈ ν.supp with c ℓ = i, dist y.w219048 z.w219048 * (dist (ν.n ℓ) v887503.o * Real.log ℓ) :=
        Finset.sum_le_sum fun ℓ _ => by
          have := mul_le_mul_of_nonneg_left (w031179 ν ℓ y z) (w964042 ℓ)
          linarith
    _ = size ν c i * dist y.w219048 z.w219048 := by rw [size, ← Finset.mul_sum, mul_comm]
    _ ≤ a * dist y.w219048 z.w219048 := mul_le_mul_of_nonneg_right (ha i) dist_nonneg

theorem w279158 {I J : Finset v642603} (h : I ⊆ J) : w006465 (w253013 J) ≤ w006465 (w253013 I) :=
  fun _ hg ω => funext fun n => congrFun (hg ω) ⟨n.1, h n.2⟩

theorem w058065 {I : Fin B → Finset v642603} (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ w006465 (w253013 (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
    (Λ : ℝ) (s : Finset (Fin B)) {g : w354531 v642603} (hg : g ∈ w006465 (w253013 (s.biUnion I))) (hy : A.w152852 y) :
    v034202 d (v804236 ν c s) Λ (A.tow058570.v481252 g y) = v034202 d (v804236 ν c s) Λ y := by
  have fix : ∀ ℓ ∈ (v804236 ν c s).supp, g • (v804236 ν c s).n ℓ = (v804236 ν c s).n ℓ := fun ℓ hℓ => by
    obtain ⟨hℓ, hs⟩ := Finset.mem_filter.1 hℓ
    exact fixed ℓ hℓ g (w279158 (Finset.subset_biUnion_of_mem I hs) hg)
  simp only [v034202, w729208 d _ fix hy, w225110]

theorem v983619 [NeZero B] {I : Fin B → Finset v642603} (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ w006465 (w253013 (I (c ℓ))), h • ν.n ℓ = ν.n ℓ) (ha : ∀ i, size ν c i ≤ a)
    {C δ Λ ε : ℝ} (hC : d.w292158 C) (hδ : 0 < δ) (hΛ : 0 < Λ) (hε : 0 < ε) {r : ℕ} (hr : δ ≤ r * δ)
    (err : C * (r * δ) * Real.log (2 * (r * δ) / δ) / 2 + 3 / 2 * Λ * (r * δ) * δ ≤ ε)
    (hz : z ∈ w566519 A δ (r * δ)) :
    ∃ t, t ^ 2 ≤ B * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2 ∧ -d.w664959 ν z ≤ Λ / 2 * w225675 z.w219048 ^ 2 + ε + B * a * t := by
  have ha0 : 0 ≤ a := (w065116 ν c 0).trans (ha 0)
  have up : ∀ s, ∀ y ∈ w566519 A δ (r * δ), v034202 d (v804236 ν c s) Λ y ≤ B * a * w225675 y.w219048 := fun s y
      hy => by
    have := w481556 d ν c ha s hy.1
    simp only [v034202]
    nlinarith [w603083 y.w219048]
  obtain ⟨y, hy, hmax, q, hq, hdist⟩ := w000990 (X := A.M.F)
    ⟨0, fun g => (A.tow058570.v050755 g 0).trans (A.tow058570.w396783 g)⟩ hI ⟨z, hz⟩
    (π := w560912.w219048) (fun g y hy => by
      rw [A.tow058570.v050755]
      exact ⟨hy.1.v481252 g, w124233 g hy.2⟩)
    (fun g y => by rw [A.tow058570.v050755, A.tow058570.v050755, w506150]) hΛ hε ha0
    (Ψ := fun s => v034202 d (v804236 ν c s) Λ)
    (fun s => ⟨⟨B * a * (r * δ), by
        rintro _ ⟨y, hy, rfl⟩
        exact (up s y hy).trans (mul_le_mul_of_nonneg_left
          (w275908 (w136977 A) (hδ.le.trans hr) hy.2) (by positivity))⟩,
      fun y hy w hw => by
        obtain ⟨u, hu, hle⟩ := w840329 d (v804236 ν c s) hC hδ hΛ.le hr hy hw
        exact ⟨u, hu, by linarith⟩⟩)
    (fun s g hg y hy => by rw [A.tow058570.v050755]; exact w058065 d ν c fixed Λ s hg hy.1)
    (fun i y _ w _ => w651316 d ν c ha Λ i y w)
  have q0 : q.w219048 = 0 := A.w197363 q fun g => (A.tow058570.v050755 g q).symm.trans (hq g)
  have w659559 : w225675 y.w219048 ≤ dist y.w219048 q := by
    have := w560912.w473092 (w136977 A) y.w219048 q
    rwa [w560912.w549154 (w136977 A), q0] at this
  refine ⟨w225675 y.w219048, ?_, ?_⟩
  · rw [← Fintype.card_fin B]
    exact (pow_le_pow_left₀ (w603083 _) w659559 2).trans hdist
  · have h1 := hmax z hz
    have h2 := up .univ y hy
    simp only [v034202, w291344] at h1 h2
    nlinarith [w603083 y.w219048]

end w010284
end w357961
