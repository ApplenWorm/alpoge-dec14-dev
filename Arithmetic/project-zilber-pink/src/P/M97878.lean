module
public import P.M22940

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w357961
open w903466

namespace w877358
variable {𝔏 : Type} [w694147 𝔏] (v : w877358 𝔏)

theorem w781866 : Continuous v.v885041 :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun y y' => by
    simpa using (v.w453492 y y').1.trans (w560912.w473092 v.w136977 y y')).continuous

theorem w569390 (y y' : w560912 𝔏) {n} (hn : v.w907786 n = 0) :
    |v.b y n - v.b y' n| ≤ dist y y' * dist n v887503.o := by
  have key := (v.w453492 y y').2.2.2.2 n v887503.o hn v.w464316
  simp only [v.w206923, sub_zero] at key
  exact key.trans (mul_le_mul_of_nonneg_right (w560912.w473092 v.w136977 y y') dist_nonneg)

theorem w394287 {n} (hn : v.w907786 n = 0) : Continuous fun y => v.b y n :=
  (LipschitzWith.of_dist_le' (K := dist n v887503.o) fun y y' => by
    simpa only [Real.dist_eq, mul_comm] using v.w569390 y y' hn).continuous
end w877358

namespace w075803.v232698
variable {R : w913560} {S : v232698 R} {u : ℕ → ℕ} (P : S.d.w157387 R.U u S.lam)

abbrev w627257 : Type := {n ∈ P.v.B | P.v.w907786 n = 0}

theorem w491757 (g : w675311) (n : w627257 P) : P.mv g n.1 ∈ {n ∈ P.v.B | P.v.w907786 n = 0} :=
  ⟨P.w430380 g _ n.2.1, (P.w016508 g _).trans n.2.2⟩

instance : MulAction w675311 (w627257 P) where
  smul g n := ⟨P.mv g n.1, w491757 P g n⟩
  one_smul n := Subtype.ext (by show P.mv 1 n.1 = n.1; rw [map_one]; rfl)
  mul_smul g h n := Subtype.ext (by show P.mv (g * h) n.1 = P.mv g (P.mv h n.1); rw [map_mul]; rfl)

instance : IsIsometricSMul w675311 (w627257 P) :=
  ⟨fun g => Isometry.of_dist_eq fun n m => (P.mv g).dist_eq n.1 m.1⟩

def w396198 (ι : S.X → w560912 P.𝔏) : S.w537143 :=
  haveI := P.v.w456682.v257266
  { B := w627257 P
    ν := fun x => ⟨P.v.v885041 (ι x), P.v.w870149 _, (P.v.w453492 (ι x) (ι x)).2.1⟩
    w427330 := fun x n => P.v.b (ι x) n.1 }

variable {P} {ι : S.X → w560912 P.𝔏} (h : w407354 ι) (w219048 : ∀ x, (ι x).w219048 = ι x)
  (val : ∀ (x : S.X) c y, S.v208099 y x.1 → S.A.w493815 S.lam c y → ι x = P.cls y)

include h w219048 val in
theorem w452220 : (w396198 P ι).v602443 := by
  have w301920 : Continuous ι := (Isometry.of_dist_eq h.v851367).continuous
  have w456294 {x : S.X} {c y} (g : w675311) (hy : S.v208099 y x.1) (sl : S.A.w493815 S.lam c y) :
      ι (g • x) = P.cls fun i => S.A.tow058570.v481252 (g i) (y i) :=
    val (g • x) c _ (v208099.v481252 hy g).1 (w194386.w445970 sl g)
  refine ⟨fun g x => Subtype.ext ?_, fun x y => ?_, fun x => ?_, fun x p q t ht => ?_, fun x => ?_,
    fun t x p => ?_, fun g x p => ?_, fun x y p q => ?_, fun x z => ?_, fun x p => ?_⟩
  · refine w267222 (f := fun x => P.v.v885041 (ι (g • x))) (g := fun x => P.mv g (P.v.v885041 (ι x)))
      (P.v.w781866.comp (w301920.comp (w298053 g).continuous))
      ((P.mv g).continuous.comp (P.v.w781866.comp w301920)) (fun x c y hy sl => ?_) x
    simp only [w456294 g hy sl, val x c y hy sl, P.w275783 c y g sl]
  · show dist (P.v.v885041 (ι x)) (P.v.v885041 (ι y)) ≤ dist x y
    exact (P.v.w453492 _ _).1.trans_eq (by rw [w219048, w219048, h.v851367])
  · show dist (P.v.v885041 (ι x)) (P.v.v885041 (ι 0)) = w225675 x
    rw [h.v665726, P.v.w016002, P.v.w128974, w219048, h.w225675]
  · have key := P.v.w144505 (ι x) p.1 q.1 t ht
    rwa [← P.v.w456682.w257364 p q ht] at key
  · show P.v.b (ι x) (P.v.v885041 (ι 0)) = 0
    rw [h.v665726, P.v.w016002, P.v.w206923]
  · show P.v.b (ι (t • x)) p.1 = t * P.v.b (ι x) p.1
    rw [h.smul, ← P.v.w110835 t 0, w560912.w352774]
  · refine w267222 (f := fun x => P.v.b (ι (g • x)) (P.mv g p.1)) (g := fun x => P.v.b (ι x) p.1)
      ((P.v.w394287 ((P.w016508 g _).trans p.2.2)).comp (w301920.comp (w298053 g).continuous))
      ((P.v.w394287 p.2.2).comp w301920) (fun x c y hy sl => ?_) x
    simp only [w456294 g hy sl, val x c y hy sl, P.w115964 c y g p.1 sl]
  · have key := le_of_abs_le ((P.v.w453492 (ι x) (ι y)).2.2.2.2 p.1 q.1 p.2.2 q.2.2)
    rwa [w219048, w219048, h.v851367] at key
  · have key := (P.v.w429547 (ι x) (ι z)).1
    rwa [w219048, w219048, h.w530770] at key
  · have key := (P.v.w429547 (ι x) (ι x)).2 p.1 p.2.2
    show dist p.1 (P.v.v885041 (ι x)) ^ 2 ≤ dist p.1 (P.v.v885041 (ι 0)) ^ 2 + w225675 x ^ 2 - 2 * P.v.b (ι x) p.1
    rw [w219048] at key
    rwa [h.v665726, P.v.w016002, ← h.w225675]

private theorem v208099.w993827 {x : S.w769829} {y : ℕ → S.A.M.F} (hy : S.v208099 y x) {ρ : ℕ → ℕ} {c : ℝ}
    (ev : ∀ᶠ i in (R.U : Filter ℕ), w904492.w327685 (y i) (ρ i) ∧ (ρ i : ℝ) ≤ c * S.lam i) :
    ∃ w, S.v208099 w x ∧ (∀ i, w904492.w327685 (w i) (min (ρ i) (⌈c⌉₊ * S.lam i))) ∧ S.A.w493815 S.lam ⌈c⌉₊ w ∧
      ∀ᶠ i in (R.U : Filter ℕ), w i = y i ∧ min (ρ i) (⌈c⌉₊ * S.lam i) = ρ i := by
  have eq : ∀ᶠ i in (R.U : Filter ℕ), min (ρ i) (⌈c⌉₊ * S.lam i) = ρ i := ev.mono fun i hi => by
    refine min_eq_left (Nat.cast_le (α := ℝ).1 ?_)
    push_cast
    exact hi.2.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil c) (Nat.cast_nonneg _))
  obtain ⟨w, hw, lw, w169351, w784294⟩ := hy.v432224 (ρ := fun i => min (ρ i) (⌈c⌉₊ * S.lam i)) (c := ⌈c⌉₊)
    ((ev.and eq).mono fun i hi => by rw [hi.2]; exact hi.1.1) fun i => min_le_right _ _
  exact ⟨w, hw, lw, w169351, w784294.and eq⟩

include h val in
theorem w440124 : w681553 u (w396198 P ι) := by
  refine ⟨fun x z y y' ρ ρ' c t ξ hy hy' ev ht => ?_, fun x z y y' c e hy hy' ev n => ?_⟩
  · obtain ⟨w, hw, lw, w169351, w784294⟩ := hy.w993827 (ev.mono fun i hi => ⟨hi.1, hi.2.2.1⟩)
    obtain ⟨w', hw', lw', w258857, w015945⟩ := hy'.w993827 (ev.mono fun i hi => ⟨hi.2.1, hi.2.2.2.1⟩)
    let t₁ : ℕ → ℚ := fun i => if 1 ≤ |t i| then t i else 1
    have w368920 : ∀ᶠ i in (R.U : Filter ℕ), t₁ i = t i := ev.mono fun i hi => by simp [t₁, hi.2.2.2.2]
    have one (i : ℕ) : 1 ≤ |t₁ i| := by
      by_cases hi : 1 ≤ |t i| <;> simp [t₁, hi]
    have lim := P.w348966 ⌈c⌉₊ w w' _ _ t₁ ξ
      (fun J => ⟨(w169351 J).1, (w258857 J).1, lw J, lw' J, min_le_right _ _, min_le_right _ _, one J⟩)
      (ht.congr' (w368920.mono fun i hi => by simp only [hi]))
    rw [← val x _ w hw w169351, ← val z _ w' hw' w258857, ← h.smul] at lim
    refine lim.congr' ((w784294.and (w015945.and w368920)).mono fun i hi => ?_)
    simp only [hi.1.1, hi.1.2, hi.2.1.1, hi.2.1.2, hi.2.2]
  · obtain ⟨w, hw, -, w169351, w784294⟩ := hy.v432224 (ρ := fun i => c * S.lam i) (ev.mono fun i hi => hi.1) fun _ => le_rfl
    obtain ⟨w', hw', -, w258857, w015945⟩ := hy'.v432224 (ρ := fun i => c * S.lam i) (ev.mono fun i hi => hi.2.1) fun _ => le_rfl
    have key := P.w677065 c w w' e w169351 w258857
      ((ev.and (w784294.and w015945)).mono fun i hi => by rw [hi.2.1, hi.2.2]; exact hi.1.2.2) n.1 n.2.1 n.2.2
    rwa [← val x c w hw w169351, ← val z c w' hw' w258857, ← h.box] at key
end w075803.v232698

end w357961
