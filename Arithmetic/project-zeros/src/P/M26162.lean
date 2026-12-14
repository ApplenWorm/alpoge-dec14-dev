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
    v089970 W (s * t) x = v089970 W s (v089970 W t x) := w357961.w963817 s t x

theorem v834731 [Fintype ι] [DecidableEq ι] (x : ι → W) : v089970 W (1 : Matrix ι ι R) x = x := w357961.v834731 x

theorem w228837 [Fintype ι] (s t : Matrix κ ι R) (x : ι → W) : v089970 W (s + t) x = v089970 W s x + v089970 W t x := w357961.w228837 s t x

theorem w237600 [Fintype ι] (x : ι → W) : v089970 W (0 : Matrix κ ι R) x = 0 := w357961.w237600 x

end w696799

def w244853 {R ι : Type} (v : ι → R) : Matrix ι Unit R := fun i _ => v i

theorem w079690 {R ι κ : Type} [CommRing R] [Fintype ι] (t : Matrix κ ι R) (v : ι → R) :
    t * w244853 v = w244853 (t.mulVec v) := by ext i j; simp [w244853, Matrix.mul_apply, Matrix.mulVec, dotProduct]

section Sub
variable {R : Type} [CommRing R] {M : v747052.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] in
theorem w208474 {A B : M.Sub ι} (h : ∀ x, x ∈ A.1 ↔ x ∈ B.1) : A = B := Subtype.ext (Submodule.ext h)
theorem v041526 {A B : M.Sub ι} {x : ι → M.W} : x ∈ (A ⊔ B).1 ↔ ∃ y ∈ A.1, ∃ z ∈ B.1, y + z = x := Submodule.mem_sup
theorem v205885 {t : Matrix κ ι R} {B : M.Sub κ} {x : ι → M.W} :
    x ∈ (B.v663963 t).1 ↔ v089970 M.W t x ∈ B.1 := Iff.rfl
theorem v998217 {U : M.Sub Unit} {x : ι → M.W} : x ∈ (U.pow ι).1 ↔ ∀ i, (fun _ => x i) ∈ U.1 := v747052.Sub.v998217

theorem v668818 : (⊤ : M.Sub Unit).pow ι = ⊤ := v747052.Sub.w594939

theorem v708928 (s : Matrix μ κ R) (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).map s = A.map (s * t) := v747052.Sub.v708928 s t A

theorem v117787 [DecidableEq ι] (A : M.Sub ι) : A.map (1 : Matrix ι ι R) = A := v747052.Sub.v117787 A

theorem w814341 [DecidableEq ι] (A : M.Sub ι) : A.v663963 (1 : Matrix ι ι R) = A := v747052.Sub.w814341 A

theorem v726718 (t : Matrix κ ι R) : (⊤ : M.Sub κ).v663963 t = ⊤ := v747052.Sub.v726718 t

theorem w583819 {U : M.Sub Unit} (t : Matrix κ ι R) {x : ι → M.W} (hx : x ∈ (U.pow ι).1) :
    v089970 M.W t x ∈ (U.pow κ).1 := by
  rw [v747052.Sub.v998217] at hx ⊢
  intro k
  have e : (fun _ : Unit => v089970 M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by funext u; simp [w357961.w830422, Finset.sum_apply]
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hx i)

theorem w406390 {U : M.Sub Unit} {x : Unit → M.W} : x ∈ (U.pow Unit).1 ↔ x ∈ U.1 := by rw [v747052.Sub.v998217]; exact ⟨fun hx => hx (), fun hx _ => hx⟩

theorem w461605 {U : M.Sub Unit} (v : ι → R) {x : Unit → M.W} (hx : x ∈ U.1) :
    v089970 M.W (w244853 v) x ∈ (U.pow ι).1 := w583819 (w244853 v) (w406390.2 hx)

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
    v265048 (s.map f) (r.map f) (fun i => f (c i)) (d.map f) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Matrix.map_mul, h.w404988, Matrix.map_one _ f.map_zero f.map_one]
  · change s.map f * (w244853 c).map f = 0
    rw [← Matrix.map_mul, h.w061424, Matrix.map_zero _ f.map_zero]
  · change r.map f * s.map f + (w244853 c).map f * d.map f = 1
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ f.map_add, h.w012600,
      Matrix.map_one _ f.map_zero f.map_one]

theorem w384921 (h : v265048 s r c d) (y : κ → M.W) : v089970 M.W s (v089970 M.W r y) = y := by rw [← w357961.w963817, h.w404988, w357961.v834731]

theorem w118087 (h : v265048 s r c d) (z : Unit → M.W) : v089970 M.W s (v089970 M.W (w244853 c) z) = 0 := by rw [← w357961.w963817, h.w061424, w357961.w237600]

theorem w502330 (h : v265048 s r c d) {x : ι → M.W} (hx : v089970 M.W s x = 0) :
    v089970 M.W (w244853 c) (v089970 M.W d x) = x := by
  have e := congrArg (fun t : Matrix ι ι R => v089970 M.W t x) h.w012600
  simpa only [w357961.w228837, w357961.w963817, w357961.v834731, hx, map_zero, zero_add] using e

variable (U : M.Sub Unit)

theorem v116500 (h : v265048 s r c d) {Y : M.Sub κ} (hY : Y ≤ U.pow κ) : (U.pow ι ⊓ Y.v663963 s).map s = Y := by
  rw [v747052.Sub.w394889]
  exact inf_eq_right.2 fun y hy => ⟨v089970 M.W r y, w583819 r (hY hy), h.w384921 y⟩

theorem w616772 (h : v265048 s r c d) (B : M.Sub κ) (u : κ → R) :
    U.pow ι ⊓ (B ⊔ U.v345744 u).v663963 s = (U.pow ι ⊓ B.v663963 s) ⊔ U.v345744 (r.mulVec u) := by
  have w573381 : ∀ (v : ι → R) (w : M.W), (fun i => v i • w) = v089970 M.W (w244853 v) (fun _ : Unit => w) := by intro v w; funext i; simp [w357961.w830422, w244853]
  have hs : ∀ w : M.W, v089970 M.W s (fun i => r.mulVec u i • w) = fun k => u k • w := by
    intro w
    have hu : (fun k => u k • w) = v089970 M.W (w244853 u) (fun _ : Unit => w) := by funext k; simp [w357961.w830422, w244853]
    rw [w573381 (r.mulVec u) w, hu, ← w357961.w963817, w079690, Matrix.mulVec_mulVec, h.w404988, Matrix.one_mulVec]
  apply le_antisymm
  · intro x hx
    have hx' : x ∈ (U.pow ι).1 ⊓ ((B ⊔ U.v345744 u).v663963 s).1 := hx
    obtain ⟨hxU, hxs⟩ := Submodule.mem_inf.1 hx'
    obtain ⟨b, hb, z, hz, hbz⟩ := Submodule.mem_sup.1 (v747052.Sub.v205885.1 hxs)
    obtain ⟨w, hw, rfl⟩ := v747052.Sub.w972515.1 hz
    have hcol : (fun i => r.mulVec u i • w) ∈ (U.pow ι).1 := by
      rw [w573381]
      exact w461605 _ hw
    refine Submodule.mem_sup.2 ⟨x - fun i => r.mulVec u i • w, ?_, _, v747052.Sub.w972515.2 ⟨w, hw, rfl⟩, sub_add_cancel _ _⟩
    refine Submodule.mem_inf.2 ⟨sub_mem hxU hcol, ?_⟩
    show v089970 M.W s (x - fun i => r.mulVec u i • w) ∈ B.1
    rw [map_sub, hs, ← hbz, add_sub_cancel_right]
    exact hb
  · refine sup_le (inf_le_inf_left _ (v747052.Sub.v698166 s le_sup_left)) ?_
    intro x hx
    obtain ⟨w, hw, rfl⟩ := v747052.Sub.w972515.1 hx
    refine Submodule.mem_inf.2 ⟨?_, ?_⟩
    · rw [w573381]
      exact w461605 _ hw
    · show v089970 M.W s (fun i => r.mulVec u i • w) ∈ (B ⊔ U.v345744 u).1
      rw [hs]
      exact Submodule.mem_sup_right (v747052.Sub.w972515.2 ⟨w, hw, rfl⟩)

theorem v466605 (h : v265048 s r c d) {Z : M.Sub ι} (w512847 : Z ≤ U.pow ι) :
    U.pow ι ⊓ (Z.map s).v663963 s = Z ⊔ U.v345744 c := by
  apply le_antisymm
  · intro x hx
    have hx' : x ∈ (U.pow ι).1 ⊓ ((Z.map s).v663963 s).1 := hx
    obtain ⟨hxU, hxs⟩ := Submodule.mem_inf.1 hx'
    obtain ⟨z, hz, hzx⟩ := v747052.Sub.v501117.1 (v747052.Sub.v205885.1 hxs)
    have w453528 : z ∈ (U.pow ι).1 := w512847 hz
    have hk : v089970 M.W s (x - z) = 0 := by rw [map_sub, hzx, sub_self]
    have hd : v089970 M.W d (x - z) ∈ U.1 := w406390.1 (w583819 d (sub_mem hxU w453528))
    have hcol : x - z ∈ (U.v345744 c).1 := ⟨_, hd, h.w502330 hk⟩
    exact Submodule.mem_sup.2 ⟨z, hz, x - z, hcol, add_sub_cancel _ _⟩
  · refine sup_le (le_inf w512847 (v747052.Sub.w122697.1 le_rfl)) ?_
    intro x hx
    obtain ⟨w, hw, rfl⟩ := v747052.Sub.v501117.1 hx
    refine Submodule.mem_inf.2 ⟨w461605 c hw, ?_⟩
    show v089970 M.W s (v089970 M.W (w244853 c) w) ∈ (Z.map s).1
    rw [h.w118087]
    exact zero_mem _

end v265048

section Rel
variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {s : Matrix κ ι R} {r : Matrix ι κ R} {c : ι → R} {d : Matrix Unit ι R}

theorem w304459 (M : w924590.{u} R) (A B : M.tov747052.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical
  have e := M.rel_map (1 : Matrix ι ι R) A B
  rwa [v747052.Sub.v117787, v747052.Sub.w814341] at e

theorem v265048.w966431 (h : v265048 s r c d) (M : w924590.{u} R) (U : M.tov747052.Sub Unit) {Y : M.tov747052.Sub κ}
    (hY : Y ≤ U.pow κ) (B : M.tov747052.Sub κ) :
    M.rel (U.pow ι ⊓ Y.v663963 s) (U.pow ι ⊓ B.v663963 s) = M.rel Y B := by
  have hP : U.pow ι ⊓ Y.v663963 s ≤ U.pow ι := inf_le_left
  calc M.rel (U.pow ι ⊓ Y.v663963 s) (U.pow ι ⊓ B.v663963 s)
      = M.rel (U.pow ι ⊓ Y.v663963 s) ((U.pow ι ⊓ Y.v663963 s) ⊓ (U.pow ι ⊓ B.v663963 s)) :=
        (M.w961613 _ _).symm
    _ = M.rel (U.pow ι ⊓ Y.v663963 s) ((U.pow ι ⊓ Y.v663963 s) ⊓ B.v663963 s) := by
        rw [← inf_assoc, inf_eq_left.2 hP]
    _ = M.rel (U.pow ι ⊓ Y.v663963 s) (B.v663963 s) := M.w961613 _ _
    _ = M.rel ((U.pow ι ⊓ Y.v663963 s).map s ⊔ B) B := (M.rel_map s _ _).symm
    _ = M.rel Y B := by rw [h.v116500 U hY, w304459]

theorem v265048.w114372 (h : v265048 s r c d) (M : w322504.{u} R) (hc : Fintype.card ι = Fintype.card κ + 1)
    (T : M.Sub κ) : w322504.w553964 (M := M) (T.v663963 s) = w322504.w553964 T + M.v296260 := by
  have hsurj : (⊤ : M.Sub ι).map s = ⊤ := by
    have e := h.v116500 (⊤ : M.Sub Unit) (Y := ⊤) (by simp)
    rwa [v668818, v726718, inf_top_eq] at e
  have w441061 : w322504.w553964 (M := M) ((⊥ : M.Sub κ).v663963 s) = M.v296260 := by
    have e := w322504.w361357 (M := M) s (⊤ : M.Sub ι)
    rw [hsurj, top_inf_eq, w322504.w038050, w322504.w038050, hc] at e
    push_cast at e
    linear_combination -e
  have e := w322504.w361357 (M := M) s (T.v663963 s)
  rw [v747052.Sub.v116500, hsurj, top_inf_eq, inf_eq_right.2 (v747052.Sub.v698166 s bot_le), w441061] at e
  exact e

end Rel

end w167928
end w357961
