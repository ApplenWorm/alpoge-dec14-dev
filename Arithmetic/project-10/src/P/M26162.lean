module

public import P.M84332

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
namespace w167928
universe u

section w696799
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ μ : Type}

theorem w830422 [Fintype ι] (t : Matrix κ ι R) (x : ι → W) (k : κ) : v089970 W t x k = ∑ i, t k i • x i := rfl

theorem w963817 [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) :
    v089970 W (s * t) x = v089970 W s (v089970 W t x) := by
  funext m
  simp only [w830422, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem v834731 [Fintype ι] [DecidableEq ι] (x : ι → W) : v089970 W (1 : Matrix ι ι R) x = x := by
  funext i
  simp [w830422, Matrix.one_apply]

theorem w228837 [Fintype ι] (s t : Matrix κ ι R) (x : ι → W) : v089970 W (s + t) x = v089970 W s x + v089970 W t x := by
  funext k
  simp [w830422, add_smul, Finset.sum_add_distrib]

theorem w237600 [Fintype ι] (x : ι → W) : v089970 W (0 : Matrix κ ι R) x = 0 := by
  funext k
  simp [w830422]

end w696799

def w244853 {R ι : Type} (v : ι → R) : Matrix ι Unit R := fun i _ => v i

theorem w079690 {R ι κ : Type} [CommRing R] [Fintype ι] (t : Matrix κ ι R) (v : ι → R) :
    t * w244853 v = w244853 (t.mulVec v) := rfl

section Sub
variable {R : Type} [CommRing R] {M : v747052.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] in
theorem w208474 {A B : M.Sub ι} (h : ∀ x, x ∈ A.1 ↔ x ∈ B.1) : A = B := Subtype.ext (Submodule.ext h)
theorem v041526 {A B : M.Sub ι} {x : ι → M.W} : x ∈ (A ⊔ B).1 ↔ ∃ y ∈ A.1, ∃ z ∈ B.1, y + z = x :=
  Submodule.mem_sup
theorem v205885 {t : Matrix κ ι R} {B : M.Sub κ} {x : ι → M.W} :
    x ∈ (B.v663963 t).1 ↔ v089970 M.W t x ∈ B.1 := Iff.rfl
theorem v998217 {U : M.Sub Unit} {x : ι → M.W} : x ∈ (U.pow ι).1 ↔ ∀ i, (fun _ => x i) ∈ U.1 := by
  simp only [v747052.Sub.pow, Submodule.mem_iInf, Submodule.mem_comap]
  rfl

theorem v668818 : (⊤ : M.Sub Unit).pow ι = ⊤ := top_le_iff.1 fun _ _ => v998217.2 fun _ => trivial

theorem v708928 (s : Matrix μ κ R) (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).map s = A.map (s * t) := by
  refine w208474 fun z => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, w963817 s t x⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, (w963817 s t x).symm⟩

theorem v117787 [DecidableEq ι] (A : M.Sub ι) : A.map (1 : Matrix ι ι R) = A := by
  refine w208474 fun z => ⟨?_, fun hz => ⟨z, hz, v834731 z⟩⟩
  rintro ⟨x, hx, rfl⟩
  rwa [v834731]

theorem w814341 [DecidableEq ι] (A : M.Sub ι) : A.v663963 (1 : Matrix ι ι R) = A :=
  w208474 fun z => by rw [v205885, v834731]

theorem v726718 (t : Matrix κ ι R) : (⊤ : M.Sub κ).v663963 t = ⊤ := top_le_iff.1 fun _ _ => trivial

theorem w583819 {U : M.Sub Unit} (t : Matrix κ ι R) {x : ι → M.W} (hx : x ∈ (U.pow ι).1) :
    v089970 M.W t x ∈ (U.pow κ).1 := by
  refine v998217.2 fun k => ?_
  have : (fun _ : Unit => v089970 M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext _
    simp [w830422]
  rw [this]
  exact U.1.sum_mem fun i _ => U.1.smul_mem _ (v998217.1 hx i)

theorem w406390 {U : M.Sub Unit} {x : Unit → M.W} : x ∈ (U.pow Unit).1 ↔ x ∈ U.1 :=
  v998217.trans ⟨fun h => h (), fun h _ => h⟩

theorem w461605 {U : M.Sub Unit} (v : ι → R) {x : Unit → M.W} (hx : x ∈ U.1) :
    v089970 M.W (w244853 v) x ∈ (U.pow ι).1 := w583819 _ (w406390.2 hx)

end Sub

structure v265048 {R ι κ : Type} [CommRing R] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (s : Matrix κ ι R) (r : Matrix ι κ R) (c : ι → R) (d : Matrix Unit ι R) : Prop where
  w404988 : s * r = 1
  w061424 : s * w244853 c = 0
  w012600 : r * s + w244853 c * d = 1

namespace v265048
variable {R : Type} [CommRing R] {M : v747052.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {s : Matrix κ ι R} {r : Matrix ι κ R} {c : ι → R} {d : Matrix Unit ι R}

theorem v508012 {R' : Type} [CommRing R'] (f : R →+* R') (h : v265048 s r c d) :
    v265048 (s.map f) (r.map f) (fun i => f (c i)) (d.map f) where
  w404988 := by rw [← Matrix.map_mul, h.w404988, Matrix.map_one _ f.map_zero f.map_one]
  w061424 := by
    have : w244853 (fun i => f (c i)) = (w244853 c).map f := rfl
    rw [this, ← Matrix.map_mul, h.w061424, Matrix.map_zero _ f.map_zero]
  w012600 := by
    have : w244853 (fun i => f (c i)) = (w244853 c).map f := rfl
    rw [this, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ f.map_add, h.w012600,
      Matrix.map_one _ f.map_zero f.map_one]

theorem w384921 (h : v265048 s r c d) (y : κ → M.W) : v089970 M.W s (v089970 M.W r y) = y := by
  rw [← w963817, h.w404988, v834731]

theorem w118087 (h : v265048 s r c d) (z : Unit → M.W) : v089970 M.W s (v089970 M.W (w244853 c) z) = 0 := by
  rw [← w963817, h.w061424, w237600]

theorem w502330 (h : v265048 s r c d) {x : ι → M.W} (hx : v089970 M.W s x = 0) :
    v089970 M.W (w244853 c) (v089970 M.W d x) = x := by
  have := w228837 (r * s) (w244853 c * d) x
  rw [h.w012600, v834731, w963817, w963817, hx, map_zero, zero_add] at this
  exact this.symm

variable (U : M.Sub Unit)

theorem v116500 (h : v265048 s r c d) {Y : M.Sub κ} (hY : Y ≤ U.pow κ) : (U.pow ι ⊓ Y.v663963 s).map s = Y := by
  refine w208474 fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact hx.2
  · refine ⟨v089970 M.W r y, ⟨w583819 r (hY hy), ?_⟩, h.w384921 y⟩
    exact v205885.2 ((h.w384921 y).symm ▸ hy)

theorem w616772 (h : v265048 s r c d) (B : M.Sub κ) (u : κ → R) :
    U.pow ι ⊓ (B ⊔ U.v345744 u).v663963 s = (U.pow ι ⊓ B.v663963 s) ⊔ U.v345744 (r.mulVec u) := by
  have hs : ∀ z, v089970 M.W s (v089970 M.W (w244853 (r.mulVec u)) z) = v089970 M.W (w244853 u) z := fun z => by
    rw [← w079690, w963817, h.w384921]
  refine w208474 fun x => ⟨?_, fun hx => ?_⟩
  · rintro ⟨hx, hx'⟩
    obtain ⟨b, hb, _, ⟨z, hz, rfl⟩, hsum⟩ := v041526.1 (v205885.1 hx')
    refine v041526.2 ⟨x - v089970 M.W (w244853 (r.mulVec u)) z, ⟨?_, ?_⟩, _, ⟨z, hz, rfl⟩, sub_add_cancel _ _⟩
    · exact Submodule.sub_mem _ hx (w461605 _ hz)
    · change v089970 M.W s _ ∈ B.1
      rw [map_sub, hs, ← hsum]
      exact (add_sub_cancel_right b _).symm ▸ hb
  · obtain ⟨y, ⟨hy, hy'⟩, _, ⟨z, hz, rfl⟩, rfl⟩ := v041526.1 hx
    refine ⟨Submodule.add_mem _ hy (w461605 _ hz), ?_⟩
    change v089970 M.W s _ ∈ (B ⊔ U.v345744 u).1
    rw [map_add]
    exact v041526.2 ⟨_, hy', _, ⟨z, hz, (hs z).symm⟩, rfl⟩

theorem v466605 (h : v265048 s r c d) {Z : M.Sub ι} (w512847 : Z ≤ U.pow ι) :
    U.pow ι ⊓ (Z.map s).v663963 s = Z ⊔ U.v345744 c := by
  refine w208474 fun x => ⟨?_, fun hx => ?_⟩
  · rintro ⟨hx, z, hz, w240261⟩
    have w441061 : v089970 M.W s (x - z) = 0 := by rw [map_sub, w240261, sub_self]
    have hd : v089970 M.W d (x - z) ∈ U.1 := w406390.1 (w583819 d (Submodule.sub_mem _ hx (w512847 hz)))
    exact v041526.2 ⟨z, hz, x - z, ⟨_, hd, h.w502330 w441061⟩, add_sub_cancel _ _⟩
  · obtain ⟨z, hz, _, ⟨w, hw, rfl⟩, rfl⟩ := v041526.1 hx
    refine ⟨Submodule.add_mem _ (w512847 hz) (w461605 _ hw), z, hz, ?_⟩
    have := h.w118087 (M := M) w
    rw [map_add]
    exact (add_zero _).symm.trans (congrArg _ this.symm)

end v265048

section Rel
variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {s : Matrix κ ι R} {r : Matrix ι κ R} {c : ι → R} {d : Matrix Unit ι R}

theorem w304459 (M : w924590.{u} R) (A B : M.tov747052.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  have := M.rel_map (1 : Matrix ι ι R) A B
  rwa [v117787, w814341] at this

theorem v265048.w966431 (h : v265048 s r c d) (M : w924590.{u} R) (U : M.tov747052.Sub Unit) {Y : M.tov747052.Sub κ}
    (hY : Y ≤ U.pow κ) (B : M.tov747052.Sub κ) :
    M.rel (U.pow ι ⊓ Y.v663963 s) (U.pow ι ⊓ B.v663963 s) = M.rel Y B := by
  have h1 := M.rel_map s (U.pow ι ⊓ Y.v663963 s) B
  rw [h.v116500 U hY, w304459] at h1
  rw [h1, ← M.w961613, ← M.w961613 _ (B.v663963 s), ← inf_inf_distrib_left, inf_assoc]

theorem v265048.w114372 (h : v265048 s r c d) (M : w322504.{u} R) (hc : Fintype.card ι = Fintype.card κ + 1)
    (T : M.Sub κ) : w322504.w553964 (M := M) (T.v663963 s) = w322504.w553964 T + M.v296260 := by
  have key : ∀ T : M.Sub κ, w322504.w553964 (M := M) (T.v663963 s) =
      w322504.w553964 T + w322504.w553964 (M := M) (v747052.Sub.v663963 s (⊥ : M.Sub κ)) := fun T => by
    have w428092 := h.v116500 (⊤ : M.Sub Unit) (Y := T) (le_top.trans v668818.ge)
    rw [v668818, top_inf_eq] at w428092
    have w441061 : T.v663963 s ⊓ v747052.Sub.v663963 s ⊥ = v747052.Sub.v663963 s ⊥ :=
      inf_eq_right.2 fun x hx => (bot_le : ⊥ ≤ T) hx
    rw [w322504.w361357 s (T.v663963 s), w428092, w441061]
  have htop := key ⊤
  rw [v726718, w322504.w038050, w322504.w038050, hc] at htop
  rw [key T]
  push_cast at htop
  linarith

end Rel

end w167928
end w357961
