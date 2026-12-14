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

theorem w356434 (g : w354531 v642603) (i : Fin B) : size (move ν g) c i = size ν c i :=
  Finset.sum_congr rfl fun ℓ _ => by
    rw [← dist_smul g (ν.n ℓ), (A.w713460 ℓ g (ν.n ℓ)).2]; rfl

theorem w291344 : v804236 ν c .univ = ν := by simp [v804236]

theorem w653658 (g : w354531 v642603) (hy : A.w152852 y) : d.w664959 (move ν g) (A.tow058570.v481252 g y) = d.w664959 ν y := by
  rw [v622112.w664959, v622112.w664959, d.w316874 g hy]
  exact congrArg _ (Finset.sum_congr rfl fun ℓ _ => congrArg _ (A.w504797 ℓ g y y _).2)

theorem w729208 {g : w354531 v642603} (h : ∀ ℓ ∈ ν.supp, g • ν.n ℓ = ν.n ℓ) (hy : A.w152852 y) :
    d.w664959 ν (A.tow058570.v481252 g y) = d.w664959 ν y := by
  rw [← w653658 d ν g hy]
  exact congrArg _ (Finset.sum_congr rfl fun ℓ hℓ => congrArg _ (congrArg _ (h ℓ hℓ).symm))

theorem w124233 (g : w354531 v642603) {δ R : ℝ} (h : w510657 y δ R) : w510657 (A.tow058570.v481252 g y) δ R :=
  ⟨fun a => congrArg ((A.act.hom g).app Unit) (h.1 a),
    (congrArg ((A.act.hom g).app Unit) h.2.1).trans (map_top _),
    fun a ha => (congrArg ((A.act.hom g).app Unit) (h.2.2 a ha)).trans (map_bot _)⟩

theorem w506150 (g : w354531 v642603) (y : A.M.F) : (A.tow058570.v481252 g y).w219048 = A.tow058570.v481252 g y.w219048 := by
  rw [w560912.w219048, A.tow058570.w882102]; rfl

theorem w225110 (g : w354531 v642603) (y : A.M.F) : w225675 (A.tow058570.v481252 g y).w219048 = w225675 y.w219048 := by
  rw [w506150, w225675, w225675, ← (A.tow058570.w342734 g).dist_eq y.w219048 0, A.tow058570.w396783]

theorem w031179 (ℓ : Nat.Primes) (y z : A.M.F) :
    (A.pl ℓ).b y (ν.n ℓ) - (A.pl ℓ).b z (ν.n ℓ) ≤ dist y.w219048 z.w219048 * dist (ν.n ℓ) v887503.o := by
  have := ((A.pl ℓ).w453492 y z).2.2.2.2 _ _ (ν.w907786 ℓ) (A.pl ℓ).w464316
  rw [(A.pl ℓ).w206923, (A.pl ℓ).w206923, sub_zero, sub_zero] at this
  exact (le_abs_self _).trans this

theorem w481556 (ha : ∀ i, size ν c i ≤ a) (s : Finset (Fin B)) (hy : A.w152852 y) :
    -d.w664959 (v804236 ν c s) y ≤ B * a * w225675 y.w219048 := by
  have total : ∑ ℓ ∈ ν.supp, dist (ν.n ℓ) v887503.o * Real.log ℓ ≤ B * a := by
    rw [← Finset.sum_fiberwise ν.supp c]
    exact (Finset.sum_le_card_nsmul .univ (size ν c) a fun i _ => ha i).trans_eq (by simp)
  have w982453 : ∑ ℓ ∈ ν.supp with c ℓ ∈ s, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ) ≤
      (∑ ℓ ∈ ν.supp, dist (ν.n ℓ) v887503.o * Real.log ℓ) * w225675 y.w219048 := by
    rw [Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun ℓ _ => ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun ℓ _ _ =>
        mul_nonneg (mul_nonneg dist_nonneg (w964042 ℓ)) (w603083 _))
    have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((A.pl ℓ).w459121 y (ν.n ℓ))) (w964042 ℓ)
    linarith
  have := mul_le_mul_of_nonneg_right total (w603083 y.w219048)
  rw [v622112.w664959]
  simp only [v804236]
  linarith [d.w285291 hy]

theorem w425965 (Λ : ℝ) (i : Fin B) (y : A.M.F) :
    v034202 d (v804236 ν c .univ) Λ y - v034202 d (v804236 ν c (Finset.univ.erase i)) Λ y =
      ∑ ℓ ∈ ν.supp with c ℓ = i, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ) := by
  have := Finset.sum_filter_add_sum_filter_not ν.supp (fun ℓ => c ℓ = i)
    fun ℓ => Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ)
  simp only [v034202, v622112.w664959, v804236, Finset.mem_univ, Finset.filter_true, Finset.mem_erase, and_true, ne_eq]
  linarith

theorem w651316 (ha : ∀ i, size ν c i ≤ a) (Λ : ℝ) (i : Fin B) (y z : A.M.F) :
    (v034202 d (v804236 ν c .univ) Λ y - v034202 d (v804236 ν c (Finset.univ.erase i)) Λ y) -
      (v034202 d (v804236 ν c .univ) Λ z - v034202 d (v804236 ν c (Finset.univ.erase i)) Λ z) ≤ a * dist y.w219048 z.w219048 := by
  rw [w425965, w425965, ← Finset.sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ha i) dist_nonneg)
  rw [size, Finset.sum_mul]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have := mul_le_mul_of_nonneg_left (w031179 ν ℓ y z) (w964042 ℓ)
  linarith

theorem w279158 {I J : Finset v642603} (h : I ⊆ J) : w006465 (w253013 J) ≤ w006465 (w253013 I) :=
  fun _ hg ω => funext fun n => congrFun (hg ω) ⟨n, h n.2⟩

theorem w058065 {I : Fin B → Finset v642603} (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ w006465 (w253013 (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
    (Λ : ℝ) (s : Finset (Fin B)) {g : w354531 v642603} (hg : g ∈ w006465 (w253013 (s.biUnion I))) (hy : A.w152852 y) :
    v034202 d (v804236 ν c s) Λ (A.tow058570.v481252 g y) = v034202 d (v804236 ν c s) Λ y := by
  rw [v034202, v034202, w225110, w729208 d _ (fun ℓ hℓ => ?_) hy]
  obtain ⟨mem, hs⟩ := Finset.mem_filter.1 hℓ
  exact fixed ℓ mem g (w279158 (Finset.subset_biUnion_of_mem I hs) hg)

theorem v983619 [NeZero B] {I : Fin B → Finset v642603} (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ w006465 (w253013 (I (c ℓ))), h • ν.n ℓ = ν.n ℓ) (ha : ∀ i, size ν c i ≤ a)
    {C δ Λ ε : ℝ} (hC : d.w292158 C) (hδ : 0 < δ) (hΛ : 0 < Λ) (hε : 0 < ε) {r : ℕ} (hr : δ ≤ r * δ)
    (err : C * (r * δ) * Real.log (2 * (r * δ) / δ) / 2 + 3 / 2 * Λ * (r * δ) * δ ≤ ε)
    (hz : z ∈ w566519 A δ (r * δ)) :
    ∃ t, t ^ 2 ≤ B * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2 ∧ -d.w664959 ν z ≤ Λ / 2 * w225675 z.w219048 ^ 2 + ε + B * a * t := by
  have a0 : 0 ≤ a := (w065116 ν c 0).trans (ha 0)
  have psi_le : ∀ s, ∀ y ∈ w566519 A δ (r * δ), v034202 d (v804236 ν c s) Λ y ≤ B * a * w225675 y.w219048 := fun s y hy =>
    (sub_le_self _ (by positivity)).trans (w481556 d ν c ha s hy.1)
  have w075877 : ∀ s, w359103 (w566519 A δ (r * δ)) w560912.w219048 Λ ε (v034202 d (v804236 ν c s) Λ) := fun s =>
    { bdd := ⟨B * a * (r * δ), Set.forall_mem_image.2 fun y hy => (psi_le s y hy).trans
        (mul_le_mul_of_nonneg_left (w275908 (w136977 A) (hδ.le.trans hr) hy.2) (by positivity))⟩
      mid := fun y hy z hz => by
        obtain ⟨u, hu, le⟩ := w840329 d (v804236 ν c s) hC hδ hΛ.le hr hy hz
        exact ⟨u, hu, by linarith⟩ }
  obtain ⟨y, hy, max, q, hq, w305471⟩ := w000990 (X := A.M.F) ⟨0, A.tow058570.w396783⟩ hI
    ⟨z, hz⟩ (fun g y hy => ⟨hy.1.v481252 g, w124233 g hy.2⟩) w506150 hΛ hε a0 w075877
    (fun s g hg y hy => w058065 d ν c fixed Λ s hg hy.1) fun i y _ z _ => w651316 d ν c ha Λ i y z
  have small : w225675 y.w219048 ≤ dist y.w219048 q := by
    have := w560912.w473092 (w136977 A) y.w219048 q
    rwa [w560912.w549154 (w136977 A), A.w197363 q hq] at this
  refine ⟨w225675 y.w219048, (pow_le_pow_left₀ (w603083 _) small 2).trans (by simpa using w305471), ?_⟩
  have := (max z hz).trans (add_le_add (psi_le _ y hy) le_rfl)
  rw [w291344, v034202] at this
  linarith

end w010284
end w357961
