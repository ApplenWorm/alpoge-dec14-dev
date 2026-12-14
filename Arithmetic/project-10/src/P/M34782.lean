import P.M10111

open w357961 w357961.w322504 w357961.v747052
open w357961.w560388.w779380 (w646443 w420888 v834982)
open w357961.w560388.w846893 (v174850 v973332 v129527 w935783 w502878)

noncomputable section
namespace w439130.w873140.w679651

section w507421
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ}
  (Z : w404550 p dep) (h : ℕ)

abbrev w311124 : Type := AddMonoidAlgebra Z.N.tov747052.w775052 (v174850 dep)

abbrev w545428 : Z.N.tov747052.w775052 →+* w311124 Z := AddMonoidAlgebra.singleZeroRingHom

theorem w178729 (f : Z.N.tov747052.w775052) :
    w545428 Z f = AddMonoidAlgebra.single 0 f := rfl

def w688339 (β : v973332 dep) : w311124 Z := AddMonoidAlgebra.single (Finsupp.single β 1) 1

def w945806 (β : v973332 dep) : Z.N.tov747052.w775052 := ∑ s ∈ (Z.r β).support, Z.r β s

def slice (β : v973332 dep) (v : ℕ) : Z.N.tov747052.w775052 := Z.G.v780494 {t | t β = v}

def w983125 (p h : ℕ) (β : v973332 dep) : ℕ := p ^ β.1.2 * h

def w192256 (β : v973332 dep) : w311124 Z :=
  ∑ v ∈ Finset.range (w983125 p h β + 1), (w688339 Z β - w545428 Z (w945806 Z β)) ^ v *
    w545428 Z (Z.ν β ^ (w983125 p h β - v) * slice Z β v)

def w524900 (β : v973332 dep) : w311124 Z :=
  ∑ v ∈ Finset.range (w983125 p h β + 1), w688339 Z β ^ v *
    w545428 Z (Z.ν β ^ (w983125 p h β - v) * slice Z β v)

def v967958 (F : v973332 dep → w311124 Z) : List (v973332 dep) → w311124 Z
  | [] => 1
  | β :: l => v967958 F l * F β

theorem w403547 (β : v973332 dep) : Z.ϱ (MvPolynomial.X β) = Z.ν β + w945806 Z β := by
  rw [Z.generator β, w945806, Finsupp.sum]

theorem w881084 {β : v973332 dep} {s : v174850 dep} (hs : s ∈ (Z.r β).support) {γ : v973332 dep}
    (hγ : γ ∈ s.support) : β.1.2 < γ.1.2 :=
  ((Z.w734052 β s hs).1 γ hγ).2

theorem w887544 {β j : v973332 dep} (hj : j.1.2 ≤ β.1.2) {s : v174850 dep}
    (hs : s ∈ (Z.r β).support) : s j = 0 :=
  Finsupp.notMem_support_iff.1 fun hjs => absurd hj (not_le.2 (w881084 Z hs hjs))

theorem w953706 (β : v973332 dep) (n : ℕ) : v981940 Z.G (Z.ν β ^ n) (Pi.single β n) := by
  have e : n • (Pi.single β 1 : v973332 dep → ℕ) = Pi.single β n := by
    ext γ; by_cases hγ : γ = β <;> simp [hγ]
  simpa [e] using v981940.pow Z.G (Z.w727026 β) n

theorem w643979 {j k : v973332 dep} (hjk : j ≠ k) (n v : ℕ) :
    Commute (Z.ν k ^ n) (slice Z j v) :=
  w622946 Z.G (w953706 Z k n) fun t => by simp [hjk]

theorem w695433 (k : v973332 dep) {s : v174850 dep} {j : v973332 dep} (hsj : s j = 0) (v : ℕ) :
    Commute (Z.r k s) (slice Z j v) :=
  w622946 Z.G (Z.w410106 k s) fun t => by simp [hsj]

theorem w346433 {k j : v973332 dep} (hj : j.1.2 ≤ k.1.2) (v : ℕ) :
    Commute (w945806 Z k) (slice Z j v) :=
  Commute.sum_left _ _ _ fun _ hs => w695433 Z k (w887544 Z hj hs) v

theorem w211826 (k j : v973332 dep) (n : ℕ) : Commute (w945806 Z k) (Z.ν j ^ n) :=
  Commute.sum_left _ _ _ fun s _ => ((Z.commute j k 0 s).2.1.symm).pow_right n

theorem w079555 (k j : v973332 dep) : Commute (w945806 Z k) (w945806 Z j) :=
  Commute.sum_left _ _ _ fun s _ => Commute.sum_right _ _ _ fun s' _ => (Z.commute k j s s').2.2

theorem w416661 (β : v973332 dep) (F : w311124 Z) : Commute (w688339 Z β) F :=
  AddMonoidAlgebra.single_commute (fun _ => AddCommute.all _ _) (fun _ => Commute.one_left _) F

theorem w659241 {j k : v973332 dep} (hjk : j ≠ k) (hj : j.1.2 ≤ k.1.2) :
    Commute (w192256 Z h j) (w545428 Z (Z.ϱ (MvPolynomial.X k))) := by
  rw [w403547]
  refine Commute.sum_left _ _ _ fun v _ => Commute.mul_left ?_ ((Commute.mul_left ?_ ?_).map _)
  · refine Commute.pow_left (Commute.sub_left (w416661 Z j _) (Commute.map ?_ _)) v
    exact Commute.add_right (by simpa using w211826 Z j k 1) (w079555 Z j k)
  · exact Commute.add_right ((Z.commute j k 0 0).1.pow_left _) (w211826 Z k j _).symm
  · exact Commute.add_right (by simpa using (w643979 Z hjk 1 v).symm)
      (w346433 Z hj v).symm

theorem w189653 (β : v973332 dep) (v : ℕ) :
    slice Z β v * Z.ν β = Z.ν β * Z.G.v780494 {t | t β + 1 = v} := by
  rw [slice, w698244 Z.G (Z.w727026 β)]
  congr 2
  ext t; simp

theorem w589669 (β : v973332 dep) :
    w192256 Z h β * w545428 Z (Z.ϱ (MvPolynomial.X β)) = w688339 Z β * w192256 Z h β -
      (w688339 Z β - w545428 Z (w945806 Z β)) ^ (w983125 p h β + 1) *
        w545428 Z (slice Z β (w983125 p h β)) := by
  set A := w688339 Z β - w545428 Z (w945806 Z β) with hA
  set T := w983125 p h β
  have w220781 : Commute (w545428 Z (w945806 Z β)) (w192256 Z h β) := by
    refine Commute.sum_right _ _ _ fun v _ => Commute.mul_right ?_ ((Commute.mul_right ?_ ?_).map _)
    · exact Commute.pow_right (Commute.sub_right (w416661 Z β _).symm (Commute.refl _)) v
    · exact w211826 Z β β _
    · exact w346433 Z le_rfl v
  have w247376 : w192256 Z h β * w545428 Z (Z.ν β) =
      A * w192256 Z h β - A ^ (T + 1) * w545428 Z (slice Z β T) := by
    simp only [w192256, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have h0 : A ^ 0 * w545428 Z (Z.ν β ^ (T - 0) * slice Z β 0) * w545428 Z (Z.ν β) = 0 := by
      rw [mul_assoc, ← map_mul, mul_assoc, w189653]
      simp [w612514]
    have hT : A * (A ^ T * w545428 Z (Z.ν β ^ (T - T) * slice Z β T)) =
        A ^ (T + 1) * w545428 Z (slice Z β T) := by
      rw [Nat.sub_self, pow_zero, one_mul, ← mul_assoc, ← pow_succ']
    rw [h0, add_zero, hT, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun u hu => ?_
    have e : T - (u + 1) + 1 = T - u := by have := Finset.mem_range.1 hu; omega
    calc A ^ (u + 1) * w545428 Z (Z.ν β ^ (T - (u + 1)) * slice Z β (u + 1)) *
          w545428 Z (Z.ν β)
        = A ^ (u + 1) * w545428 Z (Z.ν β ^ (T - (u + 1)) * (slice Z β (u + 1) * Z.ν β)) := by
          rw [mul_assoc, ← map_mul, mul_assoc]
      _ = A ^ (u + 1) * w545428 Z (Z.ν β ^ (T - u) * slice Z β u) := by
          rw [w189653, ← mul_assoc, ← pow_succ, e, slice]
          simp
      _ = A * (A ^ u * w545428 Z (Z.ν β ^ (T - u) * slice Z β u)) := by
          rw [pow_succ', mul_assoc]
  rw [w403547, map_add, mul_add, w247376, ← w220781.eq, hA]
  noncomm_ring

theorem w544868 (F : v973332 dep → w311124 Z) (l₁ l₂ : List (v973332 dep)) :
    v967958 Z F (l₁ ++ l₂) = v967958 Z F l₂ * v967958 Z F l₁ := by
  induction l₁ with
  | nil => simp [v967958]
  | cons β l ih => simp [v967958, ih, mul_assoc]

theorem w013372 (F : v973332 dep → w311124 Z) (x : w311124 Z) (l : List (v973332 dep))
    (hl : ∀ j ∈ l, Commute (F j) x) : Commute (v967958 Z F l) x := by
  induction l with
  | nil => exact Commute.one_left x
  | cons β l ih => exact (ih fun j hj => hl j (by simp [hj])).mul_left (hl β (by simp))

def w503104 (l : List (v973332 dep)) (x : v973332 dep → ℕ) : Z.N.tov747052.w775052 :=
  (l.map fun β => Z.ν β ^ x β).prod

def w383236 (l : List (v973332 dep)) (x : v973332 dep → ℕ) : v174850 dep :=
  (l.map fun β => Finsupp.single β (x β)).sum

theorem w514716 (β γ : v973332 dep) (m n : ℕ) : Commute (Z.ν β ^ m) (Z.ν γ ^ n) :=
  ((Z.commute β γ 0 0).1.pow_left m).pow_right n

theorem w544039 (l : List (v973332 dep)) (x y : v973332 dep → ℕ) :
    w503104 Z l (x + y) = w503104 Z l x * w503104 Z l y := by
  induction l with
  | nil => simp [w503104]
  | cons β l ih =>
    simp only [w503104, List.map_cons, List.prod_cons] at ih ⊢
    have hc : Commute (Z.ν β ^ y β) (l.map fun γ => Z.ν γ ^ x γ).prod :=
      Commute.list_prod_right _ _ fun g hg => by
        obtain ⟨γ, -, rfl⟩ := List.mem_map.1 hg
        exact w514716 Z β γ _ _
    rw [ih, Pi.add_apply, pow_add, mul_assoc, ← mul_assoc (Z.ν β ^ y β), hc.eq]
    simp only [mul_assoc]

theorem w478788 {l₁ l₂ : List (v973332 dep)} (hl : l₁.Perm l₂) (x : v973332 dep → ℕ) :
    w503104 Z l₁ x = w503104 Z l₂ x :=
  (hl.map _).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall fun β γ =>
    w514716 Z β γ _ _))

theorem w460811 (l : List (v973332 dep)) (x : v973332 dep → ℕ) :
    ∃ δ, v981940 Z.G (w503104 Z l x) δ := by
  induction l with
  | nil => exact ⟨0, fun t => by simp [w503104]⟩
  | cons β l ih =>
    obtain ⟨δ, hδ⟩ := ih
    exact ⟨δ + Pi.single β (x β), show v981940 Z.G (Z.ν β ^ x β * w503104 Z l x) _ from
      (w953706 Z β (x β)).mul Z.G hδ⟩

theorem w170333 {β γ : v973332 dep} (w223819 : β ≠ γ) (m : v174850 dep) (k : ℕ) :
    Commute (AddMonoidAlgebra.single m (Z.ν β ^ k)) (w524900 Z h γ) := by
  refine Commute.sum_right _ _ _ fun v _ => Commute.mul_right ?_ ?_
  · exact ((w416661 Z γ _).symm).pow_right v
  · rw [w178729]
    exact AddMonoidAlgebra.single_commute_single (AddCommute.all _ _)
      ((w514716 Z β γ _ _).mul_right (w643979 Z w223819.symm k v))

theorem w552691 (β : v973332 dep) (u : v973332 dep → ℕ) :
    w524900 Z h β * w545428 Z (Z.G.π u) = if u β ≤ w983125 p h β then
      AddMonoidAlgebra.single (Finsupp.single β (u β)) (Z.ν β ^ (w983125 p h β - u β)) *
        w545428 Z (Z.G.π u) else 0 := by
  classical
  have w220495 : ∀ v, w688339 Z β ^ v * w545428 Z (Z.ν β ^ (w983125 p h β - v) * slice Z β v) *
      w545428 Z (Z.G.π u) = if u β = v then AddMonoidAlgebra.single (Finsupp.single β (u β))
        (Z.ν β ^ (w983125 p h β - u β)) * w545428 Z (Z.G.π u) else 0 := by
    intro v
    rw [mul_assoc, ← map_mul, mul_assoc, slice, w552904]
    by_cases w573381 : u β = v
    · subst w573381
      simp only [Set.mem_ofPred_eq, ite_true, w688339, AddMonoidAlgebra.single_pow, one_pow,
        w178729, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
      simp
    · simp [w573381]
  rw [w524900, Finset.sum_mul]
  simp only [w220495]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

theorem w486976 (u : v973332 dep → ℕ) (l : List (v973332 dep)) (hl : l.Nodup) :
    v967958 Z (w524900 Z h) l * w545428 Z (Z.G.π u) =
      if ∀ β ∈ l, u β ≤ w983125 p h β then AddMonoidAlgebra.single (w383236 l u)
        (w503104 Z l fun β => w983125 p h β - u β) * w545428 Z (Z.G.π u) else 0 := by
  induction l with
  | nil => simp [v967958, w383236, w503104, AddMonoidAlgebra.one_def]
  | cons β l ih =>
    rw [List.nodup_cons] at hl
    rw [v967958, mul_assoc, w552691]
    by_cases hβ : u β ≤ w983125 p h β
    · rw [ite_eq_left hβ]
      have hc := w013372 Z (w524900 Z h)
        (AddMonoidAlgebra.single (Finsupp.single β (u β)) (Z.ν β ^ (w983125 p h β - u β))) l
        fun γ hγ => (w170333 Z h (β := β) (γ := γ)
          (fun e => hl.1 (e ▸ hγ)) _ _).symm
      rw [← mul_assoc, hc.eq, mul_assoc, ih hl.2]
      by_cases w220781 : ∀ γ ∈ l, u γ ≤ w983125 p h γ
      · have w264725 : ∀ γ ∈ β :: l, u γ ≤ w983125 p h γ := fun γ hγ => by
          rcases List.mem_cons.1 hγ with rfl | hγ
          exacts [hβ, w220781 γ hγ]
        rw [ite_eq_left w220781, ite_eq_left w264725, ← mul_assoc, AddMonoidAlgebra.single_mul_single]
        simp [w383236, w503104]
      · rw [ite_eq_right w220781, ite_eq_right fun h' => w220781 fun γ hγ => h' γ (by simp [hγ]),
          mul_zero]
    · rw [ite_eq_right hβ, mul_zero, ite_eq_right fun h' => hβ (h' β (by simp))]

variable [Fintype ι]
def v208223 (dep : ι → ℕ) : List (v973332 dep) :=
  (Finset.univ : Finset (v973332 dep)).toList.mergeSort fun a b => decide (a.1.2 ≤ b.1.2)

def w173951 : w311124 Z := v967958 Z (w192256 Z h) (v208223 dep)

omit [DecidableEq ι] in
theorem w154928 : (v208223 dep).Perm (Finset.univ : Finset (v973332 dep)).toList :=
  List.mergeSort_perm _ _

omit [DecidableEq ι] in
theorem w847559 : (v208223 dep).Nodup := w154928.nodup_iff.2 (Finset.nodup_toList _)

omit [DecidableEq ι] in
theorem w763782 (β : v973332 dep) : β ∈ v208223 dep :=
  w154928.mem_iff.2 (Finset.mem_toList.2 (Finset.mem_univ _))

omit [DecidableEq ι] in
theorem w631366 : (v208223 dep).Pairwise fun a b => a.1.2 ≤ b.1.2 := by
  have := List.pairwise_mergeSort (le := fun a b : v973332 dep => decide (a.1.2 ≤ b.1.2))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    (Finset.univ : Finset (v973332 dep)).toList
  unfold v208223
  simpa using this

theorem w137970 : (v208223 dep).toFinset = Finset.univ := by
  ext β; simp [w763782]


def w629505 (p : ℕ) (β : v973332 dep) : ι → ℝ := fun l => w502878 {l} β.1.1 / (p : ℝ) ^ β.1.2

omit [Fintype ι] in
theorem w000074 {β : v973332 dep} {S : Finset (v973332 dep)} (hS : ∀ γ ∈ S, γ.1.2 ≤ β.1.2)
    {s : v174850 dep} (hs : s ∈ (Z.r β).support) : ∀ γ ∈ s.support, γ ∉ insert β S := by
  intro γ hγ hmem
  have hlt := w881084 Z hs hγ
  rcases Finset.mem_insert.1 hmem with rfl | hmem
  · exact lt_irrefl _ hlt
  · exact absurd (hS γ hmem) (not_le.2 hlt)

section w742279
variable {V : Type} [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V] (wt : v973332 dep → V)

theorem w332578 (β : v973332 dep) (S : Finset (v973332 dep)) :
    w020247 Z.G wt (w281522 wt S) (w281522 wt S) (w688339 Z β) (wt β) :=
  w633475 β

theorem w943524 {β : v973332 dep} {S : Finset (v973332 dep)}
    (hS : ∀ s ∈ (Z.r β).support, ∀ γ ∈ s.support, γ ∉ S) {x : V}
    (hx : ∀ s ∈ (Z.r β).support, x ≤ Finsupp.weight wt s) :
    w020247 Z.G wt (w281522 wt S) (w281522 wt S) (w545428 Z (w945806 Z β)) x := by
  rw [w945806, map_sum]
  refine w836729 _ fun s hs => ?_
  rw [w178729]
  refine w232890 (Z.w410106 β s) fun t => ?_
  rw [w525930 wt s (hS s hs)]
  gcongr
  exact hx s hs

theorem w856455 {β : v973332 dep} {S : Finset (v973332 dep)} (hβ : β ∉ S) (k v : ℕ) :
    w020247 Z.G wt (w281522 wt S) (w281522 wt (insert β S))
      (w545428 Z (Z.ν β ^ k * slice Z β v)) (-(v • wt β)) := by
  rw [map_mul]
  have h₁ : w020247 Z.G wt (w281522 wt (insert β S)) (w281522 wt (insert β S))
      (w545428 Z (Z.ν β ^ k)) 0 := by
    rw [w178729]
    exact w232890 (w953706 Z β k) fun t => by
      rw [w712302 wt (Finset.mem_insert_self β S), add_zero]
  have h₂ : w020247 Z.G wt (w281522 wt S) (w281522 wt (insert β S))
      (w545428 Z (slice Z β v)) (-(v • wt β)) := by
    rw [w178729, slice]
    exact w256508 fun t ht => by
      rw [w704673 wt hβ, show t β = v from ht, sub_eq_add_neg]
  exact (h₁.mul h₂).mono (le_of_eq (add_zero _).symm)

theorem w766066 {β : v973332 dep}
    (hwt : ∀ s ∈ (Z.r β).support, wt β ≤ Finsupp.weight wt s) {S : Finset (v973332 dep)}
    (hβ : β ∉ S) (hS : ∀ γ ∈ S, γ.1.2 ≤ β.1.2) :
    w020247 Z.G wt (w281522 wt S) (w281522 wt (insert β S)) (w192256 Z h β) 0 := by
  have hA := (w332578 Z wt β (insert β S)).v121055
    (w943524 Z wt (fun s hs => w000074 Z hS hs) hwt)
  refine w836729 _ fun v _ => ((hA.pow v).mul (w856455 Z wt hβ _ v)).mono
    (le_of_eq ?_)
  simp

theorem w965347 (β : v973332 dep) {S : Finset (v973332 dep)} (hβ : β ∉ S) :
    w020247 Z.G wt (w281522 wt S) (w281522 wt (insert β S)) (w524900 Z h β) 0 :=
  w836729 _ fun v _ => (((w332578 Z wt β (insert β S)).pow v).mul
    (w856455 Z wt hβ _ v)).mono (le_of_eq (by simp))

theorem w652229 {β : v973332 dep} (hpos : 0 ≤ wt β)
    (hwt : ∀ s ∈ (Z.r β).support, wt β + wt β ≤ Finsupp.weight wt s) {S : Finset (v973332 dep)}
    (hβ : β ∉ S) (hS : ∀ γ ∈ S, γ.1.2 ≤ β.1.2) :
    w020247 Z.G wt (w281522 wt S) (w281522 wt (insert β S))
      (w192256 Z h β - w524900 Z h β) (wt β) := by
  have hd := fun s hs => w000074 Z hS (β := β) (s := s) hs
  have hB := w332578 Z wt β (insert β S)
  have hA := hB.v121055 (w943524 Z wt hd fun s hs =>
    (le_add_of_nonneg_left hpos).trans (hwt s hs))
  have hAB : w020247 Z.G wt (w281522 wt (insert β S)) (w281522 wt (insert β S))
      (w688339 Z β - w545428 Z (w945806 Z β) - w688339 Z β) (wt β + wt β) := by
    rw [sub_sub_cancel_left, ← zero_sub]
    exact w365979.v121055 (w943524 Z wt hd hwt)
  rw [w192256, w524900, ← Finset.sum_sub_distrib]
  refine w836729 _ fun v _ => ?_
  rw [← sub_mul]
  refine ((hA.v481514 hB hAB v).mul (w856455 Z wt hβ _ v)).mono (le_of_eq ?_)
  rw [add_smul, one_smul]
  abel

theorem w438947 (F : v973332 dep → w311124 Z)
    (hF : ∀ β S, β ∉ S → (∀ γ ∈ S, γ.1.2 ≤ β.1.2) →
      w020247 Z.G wt (w281522 wt S) (w281522 wt (insert β S)) (F β) 0)
    (l : List (v973332 dep)) : ∀ S : Finset (v973332 dep), l.Nodup → (∀ β ∈ l, β ∉ S) →
      l.Pairwise (fun a b => a.1.2 ≤ b.1.2) → (∀ γ ∈ S, ∀ β ∈ l, γ.1.2 ≤ β.1.2) →
      w020247 Z.G wt (w281522 wt S) (w281522 wt (S ∪ l.toFinset)) (v967958 Z F l) 0 := by
  induction l with
  | nil =>
    intro S _ _ _ _
    simpa [v967958] using (w368809 fun _ => le_rfl :
      w020247 Z.G wt (w281522 wt S) (w281522 wt S) 1 0)
  | cons β l ih =>
    intro S hnd hS w078566 w378092
    rw [List.nodup_cons] at hnd
    rw [List.pairwise_cons] at w078566
    have hl := ih (insert β S) hnd.2 (fun γ hγ hmem => by
        rcases Finset.mem_insert.1 hmem with rfl | hmem
        exacts [hnd.1 hγ, hS γ (List.mem_cons_of_mem _ hγ) hmem]) w078566.2
      (fun γ hγ b hb => by
        rcases Finset.mem_insert.1 hγ with rfl | hγ
        exacts [w078566.1 b hb, w378092 γ hγ b (List.mem_cons_of_mem _ hb)])
    have hβ := hF β S (hS β (by simp)) fun γ hγ => w378092 γ hγ β (by simp)
    have e : insert β S ∪ l.toFinset = S ∪ (β :: l).toFinset := by ext; simp
    rw [e] at hl
    simpa [v967958] using hl.mul hβ

theorem w946442 (F F₀ : v973332 dep → w311124 Z) {w₁ : V}
    (hF : ∀ β S, β ∉ S → (∀ γ ∈ S, γ.1.2 ≤ β.1.2) →
      w020247 Z.G wt (w281522 wt S) (w281522 wt (insert β S)) (F β) 0)
    (hF₀ : ∀ β S, β ∉ S → (∀ γ ∈ S, γ.1.2 ≤ β.1.2) →
      w020247 Z.G wt (w281522 wt S) (w281522 wt (insert β S)) (F₀ β) 0)
    (hD : ∀ β S, β ∉ S → (∀ γ ∈ S, γ.1.2 ≤ β.1.2) →
      w020247 Z.G wt (w281522 wt S) (w281522 wt (insert β S)) (F β - F₀ β) w₁)
    (l : List (v973332 dep)) : ∀ S : Finset (v973332 dep), l.Nodup → (∀ β ∈ l, β ∉ S) →
      l.Pairwise (fun a b => a.1.2 ≤ b.1.2) → (∀ γ ∈ S, ∀ β ∈ l, γ.1.2 ≤ β.1.2) →
      w020247 Z.G wt (w281522 wt S) (w281522 wt (S ∪ l.toFinset))
        (v967958 Z F l - v967958 Z F₀ l) w₁ := by
  induction l with
  | nil => intro S _ _ _ _; simpa [v967958] using w365979
  | cons β l ih =>
    intro S hnd hS w078566 w378092
    rw [List.nodup_cons] at hnd
    rw [List.pairwise_cons] at w078566
    have hmem : ∀ γ ∈ l, γ ∉ insert β S := fun γ hγ hmem => by
      rcases Finset.mem_insert.1 hmem with rfl | hmem
      exacts [hnd.1 hγ, hS γ (List.mem_cons_of_mem _ hγ) hmem]
    have w684102 : ∀ γ ∈ insert β S, ∀ b ∈ l, γ.1.2 ≤ b.1.2 := fun γ hγ b hb => by
      rcases Finset.mem_insert.1 hγ with rfl | hγ
      exacts [w078566.1 b hb, w378092 γ hγ b (List.mem_cons_of_mem _ hb)]
    have w236181 := hS β (by simp)
    have w466706 : ∀ γ ∈ S, γ.1.2 ≤ β.1.2 := fun γ hγ => w378092 γ hγ β (by simp)
    have e : insert β S ∪ l.toFinset = S ∪ (β :: l).toFinset := by ext; simp
    have h₁ := ih (insert β S) hnd.2 hmem w078566.2 w684102
    have h₂ := w438947 Z wt F₀ hF₀ l (insert β S) hnd.2 hmem w078566.2 w684102
    rw [e] at h₁ h₂
    have split : v967958 Z F (β :: l) - v967958 Z F₀ (β :: l) =
        (v967958 Z F l - v967958 Z F₀ l) * F β + v967958 Z F₀ l * (F β - F₀ β) := by
      simp only [v967958]; noncomm_ring
    rw [split]
    exact ((h₁.mul (hF β S w236181 w466706)).mono (le_of_eq (zero_add _).symm)).add
      ((h₂.mul (hD β S w236181 w466706)).mono (le_of_eq (add_zero _).symm))

theorem w957145
    (hwt : ∀ β, ∀ s ∈ (Z.r β).support, wt β ≤ Finsupp.weight wt s) :
    w020247 Z.G wt (w281522 wt ∅) (w281522 wt Finset.univ) (w173951 Z h) 0 := by
  have := w438947 Z wt (w192256 Z h)
    (fun β _ hβ hS => w766066 Z h wt (hwt β) hβ hS) (v208223 dep) ∅ w847559
    (by simp) w631366 (by simp)
  rwa [Finset.empty_union, w137970] at this
end w742279

end w507421
end w439130.w873140.w679651
