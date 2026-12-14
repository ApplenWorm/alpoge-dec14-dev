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
  (LipschitzWith.mk_one fun y y' => (v.w453492 y y').1.trans (w560912.w473092 v.w136977 y y')).continuous

theorem w569390 (y y' : w560912 𝔏) {n} (hn : v.w907786 n = 0) :
    |v.b y n - v.b y' n| ≤ dist y y' * dist n v887503.o := by
  have h := (v.w453492 y y').2.2.2.2 n v887503.o hn v.w464316
  rw [v.w206923, v.w206923, sub_self, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (w560912.w473092 v.w136977 y y') dist_nonneg)

theorem w394287 {n} (hn : v.w907786 n = 0) : Continuous fun y => v.b y n :=
  (LipschitzWith.of_dist_le' (K := dist n v887503.o) fun y y' =>
    (v.w569390 y y' hn).trans_eq (mul_comm _ _)).continuous
end w877358

namespace w075803.v232698
variable {R : w913560} {S : v232698 R} {u : ℕ → ℕ} (P : S.d.w157387 R.U u S.lam)

abbrev w627257 : Type := {n ∈ P.v.B | P.v.w907786 n = 0}

theorem w491757 (g : w675311) (n : w627257 P) : P.mv g n.1 ∈ {n ∈ P.v.B | P.v.w907786 n = 0} :=
  ⟨P.w430380 g _ n.2.1, (P.w016508 g _).trans n.2.2⟩

instance : MulAction w675311 (w627257 P) where
  smul g n := ⟨P.mv g n.1, w491757 P g n⟩
  one_smul n := Subtype.ext (by change P.mv 1 n.1 = n.1; rw [map_one]; rfl)
  mul_smul g h n := Subtype.ext (by change P.mv (g * h) n.1 = P.mv g (P.mv h n.1); rw [map_mul]; rfl)

instance : IsIsometricSMul w675311 (w627257 P) := ⟨fun g n n' => (P.mv g).isometry n.1 n'.1⟩

def w396198 (ι : S.X → w560912 P.𝔏) : S.w537143 :=
  haveI := P.v.w456682.v257266
  { B := w627257 P
    ν := fun x => ⟨P.v.v885041 (ι x), P.v.w870149 _, (P.v.w453492 (ι x) (ι x)).2.1⟩
    w427330 := fun x n => P.v.b (ι x) n.1 }

variable {P} {ι : S.X → w560912 P.𝔏} (h : w407354 ι) (w219048 : ∀ x, (ι x).w219048 = ι x)
  (val : ∀ (x : S.X) c y, S.v208099 y x.1 → S.A.w493815 S.lam c y → ι x = P.cls y)

include h w219048 val in
theorem w452220 : (w396198 P ι).v602443 := by
  have cont : Continuous ι := (Isometry.of_dist_eq h.v851367).continuous
  have base : ((w396198 P ι).ν 0).1 = v887503.o := by
    change P.v.v885041 (ι 0) = v887503.o
    rw [h.v665726, P.v.w016002]
  have w194424 : ∀ (g : w675311) (x : S.X) c y, S.v208099 y x.1 → S.A.w493815 S.lam c y →
      ι (g • x) = P.cls fun i => S.A.tow058570.v481252 (g i) (y i) := fun g x c y hy sl =>
    val (g • x) c _ (hy.v481252 g).1 (w194386.w445970 sl g)
  refine ⟨fun g x => Subtype.ext ?_, fun x y => ?_, fun x => ?_, fun x p q t ht => ?_, fun x => ?_,
    fun t x p => ?_, fun g x p => ?_, fun x y p q => ?_, fun x z => ?_, fun x p => ?_⟩
  · refine w267222 (f := fun x => P.v.v885041 (ι (g • x))) (g := fun x => P.mv g (P.v.v885041 (ι x)))
      (P.v.w781866.comp (cont.comp (w298053 g).continuous))
      ((P.mv g).continuous.comp (P.v.w781866.comp cont)) (fun x c y hy sl => ?_) x
    rw [w194424 g x c y hy sl, val x c y hy sl, P.w275783 c y g sl]
  · exact (P.v.w453492 (ι x) (ι y)).1.trans_eq (by rw [w219048, w219048, h.v851367])
  · change dist (P.v.v885041 (ι x)) ((w396198 P ι).ν 0).1 = _
    rw [base, P.v.w128974, w219048, h.w225675]
  · have := P.v.w144505 (ι x) p.1 q.1 t ht
    rwa [← P.v.w456682.w257364 p q ht] at this
  · change P.v.b (ι x) ((w396198 P ι).ν 0).1 = 0
    rw [base, P.v.w206923]
  · change P.v.b (ι (t • x)) p.1 = t * P.v.b (ι x) p.1
    rw [h.smul, ← P.v.w110835 t 0, w560912.w352774]
  · refine w267222 (f := fun x => P.v.b (ι (g • x)) (P.mv g p.1)) (g := fun x => P.v.b (ι x) p.1)
      ((P.v.w394287 (g • p).2.2).comp (cont.comp (w298053 g).continuous))
      ((P.v.w394287 p.2.2).comp cont) (fun x c y hy sl => ?_) x
    rw [w194424 g x c y hy sl, val x c y hy sl, P.w115964 c y g _ sl]
  · have := (P.v.w453492 (ι x) (ι y)).2.2.2.2 p.1 q.1 p.2.2 q.2.2
    rw [w219048, w219048, h.v851367] at this
    exact (le_abs_self _).trans this
  · have := (P.v.w429547 (ι x) (ι z)).1
    rwa [w219048, w219048, h.w530770] at this
  · have := (P.v.w429547 (ι x) (ι x)).2 p.1 p.2.2
    rwa [w219048, h.w225675, ← base] at this

include h val in
theorem w440124 : w681553 u (w396198 P ι) := by
  classical
  refine ⟨fun x z y y' ρ ρ' c t ξ hy hy' good lim => ?_, fun x z y y' c e hy hy' good n => ?_⟩
  · let G : ℕ → Prop := fun i => (ρ i : ℝ) ≤ c * S.lam i ∧ (ρ' i : ℝ) ≤ c * S.lam i ∧ 1 ≤ |t i|
    have hG : ∀ᶠ i in (R.U : Filter ℕ), G i := good.mono fun i hi => hi.2.2
    have bound : ∀ i (r : ℕ), (G i → (r : ℝ) ≤ c * S.lam i) → (if G i then r else 0) ≤ ⌈c⌉₊ * S.lam i := by
      intro i r hr
      split_ifs with hi
      · exact_mod_cast (hr hi).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil c) (Nat.cast_nonneg _))
      · exact Nat.zero_le _
    obtain ⟨w, hw, w501155, sl, e⟩ := hy.v432224 (ρ := fun i => if G i then ρ i else 0) (c := ⌈c⌉₊)
      (good.mono fun i hi => by rw [ite_eq_left hi.2.2]; exact hi.1) fun i => bound i _ fun hi => hi.1
    obtain ⟨w', hw', w980239, sl', e'⟩ := hy'.v432224 (ρ := fun i => if G i then ρ' i else 0) (c := ⌈c⌉₊)
      (good.mono fun i hi => by rw [ite_eq_left hi.2.2]; exact hi.2.1) fun i => bound i _ fun hi => hi.2.1
    have := P.w348966 ⌈c⌉₊ w w' _ _ (fun i => if G i then t i else 1) ξ
      (fun i => ⟨(sl i).1, (sl' i).1, w501155 i, w980239 i, bound i _ fun hi => hi.1, bound i _ fun hi => hi.2.1, ?_⟩)
      (lim.congr' (hG.mono fun i hi => by simp only [ite_eq_left hi]))
    · change Tendsto _ _ (𝓝 (P.v.b (ι x) (P.v.v885041 (ι (ξ • z)))))
      rw [h.smul, val x _ w hw sl, val z _ w' hw' sl']
      refine this.congr' ?_
      filter_upwards [hG, e, e'] with i hi e e'
      simp only [ite_eq_left hi, e, e']
    · split_ifs with hi
      exacts [hi.2.2, by simp]
  · obtain ⟨w, hw, -, sl, e₁⟩ := hy.v432224 (c := c) (good.mono fun i hi => hi.1) fun i => le_rfl
    obtain ⟨w', hw', -, sl', e₂⟩ := hy'.v432224 (c := c) (good.mono fun i hi => hi.2.1) fun i => le_rfl
    change P.v.b (ι x) n.1 + P.v.b (ι z) n.1 - e ≤ P.v.b (ι (x ⊞ z)) n.1
    rw [h.box, val x _ w hw sl, val z _ w' hw' sl']
    refine P.w677065 c w w' e sl sl' ?_ n.1 n.2.1 n.2.2
    filter_upwards [good, e₁, e₂] with i hi e₁ e₂
    rw [e₁, e₂]
    exact hi.2.2
end w075803.v232698

end w357961
