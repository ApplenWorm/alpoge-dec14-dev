module
public import P.M51217
public import P.M15277

@[expose] public section
namespace w439130.v875870
open w667230 w439130.V.w052580 w439130.v875870.w230808

variable {k : Type} [Field k] {V : w667230 k}

private theorem w505721 {D : V.v211053} {U : V.X.affineOpens} {f : V.K} (hf : D.w660656 U f)
    {x : V.X} (hx : x ∈ U.1) (hD : x ∉ D.v843634) : w784698 x f := by
  have hD' : w784698 x (D.eqn x) := by
    by_contra h
    exact hD h
  have h := (hf x hx).mul hD'
  rwa [div_mul_cancel₀ f (D.w707000 x)] at h

private theorem w986827 {D : V.v211053} {y : V.X} {f g : V.K} (hf : w784698 y (f / D.eqn y))
    (hg : w784698 y (g / D.eqn y)) : w784698 y (f / g) := by
  have h := hf.mul hg.v308409
  rwa [inv_div, div_mul_div_cancel₀ (D.w707000 y)] at h

private theorem w927960 {F : Type} [Field F] [Algebra k F] (P : V.v294081 F) {u v : V.K} (hu : w784698 P.pt u)
    (w573381 : w784698 P.pt v) : P.v080867 (u / v) = P.v080867 u * (P.v080867 v)⁻¹ := by
  rw [div_eq_mul_inv, P.w289981 hu.2.1 w573381.2.2, P.w196657 w573381]

private theorem w395226 (hL : w110534) {F : Type} [Field F] [NumberField F] (w : w877358 F) {l : ℝ}
    {u v : F} (hu : u ≠ 0) (w573381 : v ≠ 0) {A B C : ℕ+} (hA : |l + Real.log (w.norm v)| ≤ Real.log (w.bound A))
    (hB : w.norm (u * v⁻¹) ≤ w.bound B) (hC : w.norm (v * u⁻¹) ≤ w.bound C) :
    |l + Real.log (w.norm u)| ≤ Real.log (w.bound (A * B * C)) := by
  have hpos : ∀ x : F, x ≠ 0 → 0 < w.norm x := fun x hx =>
    lt_of_le_of_ne ((hL F).1 w x x).2.2.1 (Ne.symm fun h => hx ((((hL F).1 w x x).2.2.2.1).1 h))
  have hquot : ∀ x y : F, x ≠ 0 → y ≠ 0 →
      Real.log (w.norm (x * y⁻¹)) = Real.log (w.norm x) - Real.log (w.norm y) := fun x y hx hy => by
    rw [((hL F).1 w x y⁻¹).1, ((hL F).1 w y y).2.1, Real.log_mul (hpos x hx).ne' (inv_pos.2 (hpos y hy)).ne',
      Real.log_inv, sub_eq_add_neg]
  have hbound : ∀ N : ℕ+, 1 ≤ w.bound N := fun N => ((hL F).2.1 w N N).1
  have hB' := Real.log_le_log (hpos _ (mul_ne_zero hu (inv_ne_zero w573381))) hB
  have hC' := Real.log_le_log (hpos _ (mul_ne_zero w573381 (inv_ne_zero hu))) hC
  rw [hquot u v hu w573381] at hB'
  rw [hquot v u w573381 hu] at hC'
  have w274833 := Real.log_nonneg (hbound B)
  have w547986 := Real.log_nonneg (hbound C)
  have w713276 : ∀ N : ℕ+, w.bound N ≠ 0 := fun N => (one_pos.trans_le (hbound N)).ne'
  rw [((hL F).2.1 w (A * B) C).2.1, ((hL F).2.1 w A B).2.1, Real.log_mul (mul_ne_zero (w713276 A) (w713276 B)) (w713276 C),
    Real.log_mul (w713276 A) (w713276 B)]
  rw [abs_le] at hA ⊢
  constructor <;> linarith [hA.1, hA.2]

theorem w295738 : w230808 := by
  intro hL hB hC k _ _ V D l U f s t hW hf ht N
  by_cases w713276 : ∃ x, x ∈ U.1
  swap
  · exact ⟨1, fun F _ _ _ P w hP => absurd ⟨P.pt, hP⟩ w713276⟩
  choose w094395 fx w986635 w370229 hxU hfx htx w374197 using hW
  obtain ⟨n, xa, g, c, hreg, hsum, w462571⟩ := hC k V U (fun x => (w094395 x).1) w713276 hxU
  obtain ⟨M, hM⟩ := w057872 hL hB ht g c (fun a y hy => (hreg a y hy).1)
    (fun a y hy => (hreg a y hy).2.1) hsum N
  have w525770 : ∀ x (j : Fin (w986635 x)), ∀ y ∈ (w094395 x).1, w078076 y (w370229 x j) := fun x j =>
    (htx x (w370229 x j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩)
  have hquot : ∀ x, ∀ y ∈ U.1, y ∈ (w094395 x).1 → w784698 y (f / fx x) := fun x y hy hyx =>
    w986827 (hf y hy) (hfx x y hyx)
  have w037491 : ∀ x, ∀ y ∈ U.1, y ∈ (w094395 x).1 → w784698 y (fx x / f) := fun x y hy hyx => by
    rw [← inv_div]
    exact (hquot x y hy hyx).v308409
  have w189907 : ∀ (a : Fin n) (h : V.K), (∀ y ∈ U.1, y ∈ (w094395 (xa a)).1 → w078076 y h) → ∃ N' : ℕ+,
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.v294081 F) (w : w877358 F), P.pt ∈ U.1 →
        w078076 P.pt h → (∀ j, w.norm (P.v080867 (t j)) ≤ w.bound N) → 1 ≤ w.bound M * w.norm (P.v080867 (g a)) →
          w.norm (P.v080867 h) ≤ w.bound N' := by
    intro a h hh
    obtain ⟨e, he⟩ := w462571 a h hh
    exact w371360 hL hB ht (fun y hy => (hreg a y hy).1) he N M
  choose NT w690640 using fun a (j : Fin (w986635 (xa a))) => w189907 a (w370229 (xa a) j) fun y _ hy => w525770 _ j y hy
  choose w825476 w068227 using fun a => w189907 a (f / fx (xa a)) fun y hy hyx => (hquot _ y hy hyx).2.1
  choose w105562 w751008 using fun a => w189907 a (fx (xa a) / f) fun y hy hyx => (w037491 _ y hy hyx).2.1
  choose w219913 w493987 using fun a => w374197 (xa a) (∏ j, NT a j)
  refine ⟨∏ a, w219913 a * w825476 a * w105562 a, fun F _ _ _ P w w654338 w883164 w462405 => ?_⟩
  obtain ⟨a, ha⟩ := hM F P w w654338 w462405
  have hga : w784698 P.pt (g a) := by
    refine P.w603097.1 fun h0 => ?_
    rw [h0, (((hL F).1 w 0 0).2.2.2.1).2 rfl, mul_zero] at ha
    exact absurd ha (by norm_num)
  have hPx : P.pt ∈ (w094395 (xa a)).1 := (hreg a P.pt w654338).2.2 hga
  have hfP : w784698 P.pt f := w505721 hf w654338 w883164
  have w655404 : w784698 P.pt (fx (xa a)) := w505721 (hfx _) hPx w883164
  have w752705 := w493987 a F P w hPx w883164 fun j =>
    (w690640 a j F P w w654338 (w525770 _ j _ hPx) w462405 ha).trans (w317131 hL w (NT a) j)
  have hQa := w068227 a F P w w654338 (hquot _ _ w654338 hPx).2.1 w462405 ha
  have w533920 := w751008 a F P w w654338 (w037491 _ _ w654338 hPx).2.1 w462405 ha
  rw [w927960 P hfP w655404] at hQa
  rw [w927960 P w655404 hfP] at w533920
  have w313712 : 1 ≤ w.bound (w219913 a * w825476 a * w105562 a) := ((hL F).2.1 w _ 1).1
  exact (w395226 hL w (P.w603097.2 hfP) (P.w603097.2 w655404) w752705 hQa w533920).trans
    (Real.log_le_log (one_pos.trans_le w313712) (w317131 hL w (fun a => w219913 a * w825476 a * w105562 a) a))

end w439130.v875870
