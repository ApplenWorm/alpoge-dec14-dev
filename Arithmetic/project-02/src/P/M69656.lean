module
public import P.M48607
public import P.M89239

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial

namespace w766761
variable {S : w192698} {O : ValuationSubring S.E}

theorem w824842 {p : S.G.v294081 S.E} {x y : Fin (S.r + 1) → S.E} {o : Fin (S.r + 1)} (hx : p.v753664 x)
    (hy : p.v753664 y) (hxo : x o = 1) (hyo : y o = 1) : x = y := by
  obtain ⟨u, -, rfl⟩ := hx.w317189 hy
  have hu : u = 1 := by simpa [hxo] using hyo
  simp [hu]

theorem w057055 {e z : Fin (S.r + 1) → S.E} {γ : O.ValueGroup} (he : ∀ l, e l ∈ O) (hγ : γ < 1)
    (hz : ∀ l, O.valuation (z l - e l) ≤ γ) (l : Fin (S.r + 1)) : z l ∈ O := by
  rw [← O.valuation_le_one_iff, show z l = (z l - e l) + e l by ring]
  exact Valuation.map_add_le _ ((hz l).trans hγ.le) ((O.valuation_le_one_iff _).2 (he l))

def w579319 (j : Fin S.G.n) (o : Fin (S.r + 1)) (a w : Fin (S.r + 1) → S.E) : Fin (S.r + 1) → S.E :=
  fun l => aeval (Sum.elim a w) (S.G.law j l) / aeval (Sum.elim a w) (S.G.law j o)

theorem w177221 {p q : S.G.v294081 S.E} {a w : Fin (S.r + 1) → S.E} (hp : p.v753664 a) (hq : q.v753664 w)
    {j : Fin S.G.n} {o : Fin (S.r + 1)} (h : aeval (Sum.elim a w) (S.G.law j o) ≠ 0) :
    (p - q).v753664 (w579319 j o a w) ∧ w579319 j o a w o = 1 := by
  refine ⟨?_, by simp [w579319, h]⟩
  have hs := (S.G.sound _ p q a w hp hq j o h).smul (inv_ne_zero h)
  have he : w579319 j o a w = (aeval (Sum.elim a w) (S.G.law j o))⁻¹ • fun l => aeval (Sum.elim a w) (S.G.law j l) := by
    funext l
    simp [w579319, div_eq_mul_inv, mul_comm]
  rw [he]
  exact hs

theorem w471617 (hO : S.w966096 O) {j : Fin S.G.n} {o : Fin (S.r + 1)} {γ γ' : O.ValueGroup} (hγ : γ < 1)
    (hγ' : γ' < 1) {x x₀ y y₀ : Fin (S.r + 1) → S.E} (hx : ∀ l, x l ∈ O) (hx₀ : ∀ l, x₀ l ∈ O)
    (hy : ∀ l, y l ∈ O) (hy₀ : ∀ l, y₀ l ∈ O) (hxx : ∀ l, O.valuation (x l - x₀ l) ≤ γ)
    (w315725 : ∀ l, O.valuation (y l - y₀ l) ≤ γ')
    (hc : O.valuation (aeval (Sum.elim x₀ y₀) (S.G.law j o)) = 1) :
    (∀ l, (w579319 j o x y l, w579319 j o x y₀ l, w579319 j o x₀ y l, w579319 j o x₀ y₀ l) ∈
      w398655 O γ γ') ∧ O.valuation (aeval (Sum.elim x y) (S.G.law j o)) = 1 ∧
      O.valuation (aeval (Sum.elim x y₀) (S.G.law j o)) = 1 ∧
      O.valuation (aeval (Sum.elim x₀ y) (S.G.law j o)) = 1 := by
  have hB := w996070 (S.G.law j o) (hO.1 j o) hx hx₀ hy hy₀ hxx w315725
  refine ⟨fun l => ?_, w856719 hγ hγ' hB hc⟩
  have hA := w996070 (S.G.law j l) (hO.1 j l) hx hx₀ hy hy₀ hxx w315725
  convert Subring.mul_mem _ hA (w376746 hγ hγ' hB hc) using 1
  simp [w579319, div_eq_mul_inv]

theorem w140447 (hO : S.w966096 O) {o : Fin (S.r + 1)} {e : Fin (S.r + 1) → S.E} (he : S.ω.w402805 o e)
    (h0 : (0 : S.G.v294081 S.E).v753664 e) (w578394 : ∀ l, e l ∈ O) {p q : S.G.v294081 S.E} {x y : Fin (S.r + 1) → S.E}
    {γ γ' : O.ValueGroup} (hp : p.v753664 x) (hq : q.v753664 y) (hxo : x o = 1) (hyo : y o = 1) (hγ : γ < 1)
    (hγ' : γ' < 1) (hxe : ∀ l, O.valuation (x l - e l) ≤ γ) (w446436 : ∀ l, O.valuation (y l - e l) ≤ γ') :
    ∃ z, (p + q).v753664 z ∧ z o = 1 ∧ ∀ l, O.valuation (z l - x l - y l + e l) ≤ γ * γ' := by
  have hprim : S.v661921 O e := ⟨w578394, o, he.1, by rw [he.2.1, map_one]⟩
  obtain ⟨j, hj⟩ := hO.2.2 0 0 e e h0 h0 hprim hprim
  have hc : O.valuation (aeval (Sum.elim e e) (S.G.law j o)) = 1 := by
    have w783849 := w353635.w938732 h0 h0 hj
    rw [sub_zero] at w783849
    obtain ⟨u, -, w219420⟩ := h0.w317189 w783849
    have w734129 : aeval (Sum.elim e e) (S.G.law j o) = u := by
      simpa [he.2.1] using congrFun w219420 o
    obtain ⟨w759742, o₁, -, ho₁⟩ := hj
    have w577136 : O.valuation (aeval (Sum.elim e e) (S.G.law j o₁)) = 1 := ho₁
    have h1 : aeval (Sum.elim e e) (S.G.law j o₁) = u * e o₁ := by
      simpa using congrFun w219420 o₁
    refine le_antisymm ((O.valuation_le_one_iff _).2 (w759742 o)) ?_
    rw [w734129]
    calc (1 : O.ValueGroup) = O.valuation u * O.valuation (e o₁) := by rw [← map_mul, ← h1, w577136]
      _ ≤ O.valuation u := mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (w578394 o₁))
  have w538510 := w057055 w578394 hγ hxe
  have w598112 := w057055 w578394 hγ' w446436
  have hee : ∀ l, O.valuation (e l - e l) ≤ γ := fun l => by simp
  have w799016 : w579319 j o e e = e := by
    obtain ⟨h, h1⟩ := w177221 h0 h0 (o := o) (j := j) (fun h => by simp [h] at hc)
    rw [sub_zero] at h
    exact w824842 h h0 h1 he.2.1
  obtain ⟨hQ₁, -, -, hd₁⟩ := w471617 hO hγ hγ' w578394 w578394 w598112 w578394 hee w446436 hc
  obtain ⟨hn, hno⟩ := w177221 (j := j) (o := o) h0 hq (fun h => by simp [h] at hd₁)
  set y' := w579319 j o e y
  have w104337 : ∀ l, O.valuation (y' l - e l) ≤ γ' := fun l => by
    have h := (hQ₁ l).2.2.2.2.2.2.1
    rwa [w799016] at h
  have w452849 := w057055 w578394 hγ' w104337
  obtain ⟨hQ, hd, hd', w836134⟩ := w471617 hO hγ hγ' w538510 w578394 w452849 w578394 hxe w104337 hc
  obtain ⟨hz, w884877⟩ := w177221 (j := j) (o := o) hp hn (fun h => by simp [h] at hd)
  obtain ⟨hx', w783160⟩ := w177221 (j := j) (o := o) hp h0 (fun h => by simp [h] at hd')
  obtain ⟨w417329, w761047⟩ := w177221 (j := j) (o := o) h0 hn (fun h => by simp [h] at w836134)
  rw [sub_zero] at hx'
  rw [zero_sub, sub_neg_eq_add] at hz
  rw [zero_sub, zero_sub, neg_neg] at w417329
  have w913650 : w579319 j o x e = x := w824842 hx' hp w783160 hxo
  have w831466 : w579319 j o e y' = y := w824842 w417329 hq w761047 hyo
  refine ⟨_, hz, w884877, fun l => ?_⟩
  have h := (hQ l).2.2.2.2.2.2.2.2
  rwa [w913650, w831466, w799016] at h

theorem w696573 (hO : S.w966096 O) {u : S.G.v294081 S.E} {m : ℕ} (hu : S.v154270 O u 0)
    (hm : O.valuation (m : S.E) = 1) (w952903 : m • u = 0) : u = 0 := by
  obtain ⟨x, y, hx, hy, hxp, hxy⟩ := hu
  obtain ⟨w598112, o, ho, hyo⟩ := w353635.w738463 hxp hxy
  have hxo : O.valuation (x o) = 1 := by
    rw [show x o = y o + (x o - y o) by ring, Valuation.map_add_eq_of_lt_left _ (by rw [hyo]; exact hxy o), hyo]
  have w723147 : x o ≠ 0 := fun h => by simp [h] at hxo
  have w142184 : y o ≠ 0 := fun h => by simp [h] at hyo
  set e : Fin (S.r + 1) → S.E := (y o)⁻¹ • y with w878028
  set x' : Fin (S.r + 1) → S.E := (x o)⁻¹ • x with w100446
  have h0 : (0 : S.G.v294081 S.E).v753664 e := hy.smul (inv_ne_zero w142184)
  have hu : u.v753664 x' := hx.smul (inv_ne_zero w723147)
  have w615261 : e o = 1 := by simp [w878028, w142184]
  have w783160 : x' o = 1 := by simp [w100446, w723147]
  have he : S.ω.w402805 o e := ⟨ho, w615261, w473788.v294081.v753664.v754373 S.homogeneous h0⟩
  have w578394 : ∀ l, e l ∈ O := fun l => by
    have hinv : (y o)⁻¹ ∈ O := by rw [← O.valuation_le_one_iff, map_inv₀, hyo, inv_one]
    simp only [w878028, Pi.smul_apply, smul_eq_mul]
    exact mul_mem hinv (w598112 l)
  have w337904 : ∀ l, O.valuation (x' l - e l) < 1 := fun l => by
    have key : x' l - e l = ((x l - y l) * y o + y l * (y o - x o)) * ((x o)⁻¹ * (y o)⁻¹) := by
      simp only [w100446, w878028, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    rw [key, map_mul, map_mul, map_inv₀, map_inv₀, hxo, hyo, inv_one, mul_one, mul_one]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul, hyo, mul_one]
      exact hxy l
    · rw [map_mul]
      refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (w598112 l))).trans_lt ?_
      rw [Valuation.map_sub_swap]
      exact hxy o
  set γ := Finset.univ.sup' Finset.univ_nonempty fun l => O.valuation (x' l - e l) with w173731
  have hγ : γ < 1 := (Finset.sup'_lt_iff _).2 fun l _ => w337904 l
  have hle : ∀ l, O.valuation (x' l - e l) ≤ γ := fun l =>
    Finset.le_sup' (fun l => O.valuation (x' l - e l)) (Finset.mem_univ l)
  have w083891 : γ * γ ≤ γ := mul_le_of_le_one_left' hγ.le
  have step : ∀ k : ℕ, ∃ z, (k • u).v753664 z ∧ z o = 1 ∧ (∀ l, O.valuation (z l - e l) ≤ γ) ∧
      ∀ l, O.valuation (z l - e l - k * (x' l - e l)) ≤ γ * γ := by
    intro k
    induction k with
    | zero => exact ⟨e, by rw [zero_smul]; exact h0, w615261, fun l => by simp, fun l => by simp⟩
    | succ k ih =>
      obtain ⟨z, hz, w884877, w629826, w579332⟩ := ih
      obtain ⟨z', hz', w027490, w948327⟩ := w140447 hO he h0 w578394 hz hu w884877 w783160 hγ hγ w629826 hle
      have hk : ∀ l, O.valuation (z' l - e l - ((k + 1 : ℕ) : S.E) * (x' l - e l)) ≤ γ * γ := fun l => by
        rw [show z' l - e l - ((k + 1 : ℕ) : S.E) * (x' l - e l) =
          (z' l - z l - x' l + e l) + (z l - e l - k * (x' l - e l)) by push_cast; ring]
        exact Valuation.map_add_le _ (w948327 l) (w579332 l)
      refine ⟨z', by rw [succ_nsmul]; exact hz', w027490, fun l => ?_, hk⟩
      rw [show z' l - e l = (z' l - e l - ((k + 1 : ℕ) : S.E) * (x' l - e l)) +
        ((k + 1 : ℕ) : S.E) * (x' l - e l) by ring]
      refine Valuation.map_add_le _ ((hk l).trans w083891) ?_
      rw [map_mul]
      exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (natCast_mem O _))).trans (hle l)
  obtain ⟨z, hz, w884877, -, w172296⟩ := step m
  rw [w952903] at hz
  have w629826 : z = e := w824842 hz h0 w884877 w615261
  have w740289 : ∀ l, O.valuation (x' l - e l) ≤ γ * γ := fun l => by
    have h := w172296 l
    rwa [w629826, sub_self, zero_sub, Valuation.map_neg, map_mul, hm, one_mul] at h
  have w528902 : γ = 0 := by
    by_contra w713276
    have h1 : γ ≤ γ * γ := Finset.sup'_le _ _ fun l _ => w740289 l
    have h2 := mul_le_mul_left h1 γ⁻¹
    rw [mul_inv_cancel₀ w713276, mul_assoc, mul_inv_cancel₀ w713276, mul_one] at h2
    exact absurd hγ (not_lt.2 h2)
  have w523385 : x' = e := funext fun l => by
    have h := hle l
    rw [w528902] at h
    exact sub_eq_zero.1 ((Valuation.zero_iff _).1 (le_antisymm h zero_le'))
  rw [w523385] at hu
  exact hu.ext h0

end w766761

open w766761 in
theorem w955568 : w766761 := fun _ _ hO =>
  ⟨fun _ _ he h0 w578394 _ _ _ _ _ _ hp hq hxo hyo hγ hγ' hxe w446436 => w140447 hO he h0 w578394 hp hq hxo hyo hγ hγ' hxe w446436,
    fun _ _ hu hm w952903 => w696573 hO hu hm w952903⟩

end w387988.w430892
