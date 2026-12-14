module
public import P.M72557

@[expose] public section

noncomputable section
namespace w439130.v875870.w753611
open w351061 NumberField Height Module w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w214750.v518328 w439130.V.w052580 w667230

variable {G : ℕ → ℕ}

def w983284 (G : ℕ → ℕ) (g : ℕ) : ℕ := G^[3] (g + 1)

def w486657 (G : ℕ → ℕ) (g : ℕ) : ℕ := (g + 1) * G (w983284 G g)

def w470679 (G : ℕ → ℕ) (e : ℕ → ℕ → ℕ) (g d : ℕ) : ℕ := e (w486657 G g) d + G (w486657 G g)

private theorem w799702 (hG : w767388 G) (c : ℕ) : c + 2 ≤ G c :=
  (Nat.le_self_pow (by omega) (c + 2)).trans (hG.2 c)

private theorem w914967 (hG : w767388 G) (c : ℕ) : (c + 2) * (c + 2) ≤ G c := by
  calc (c + 2) * (c + 2) = (c + 2) ^ 2 := (sq _).symm
    _ ≤ (c + 2) ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G c := hG.2 c

private theorem w496146 (hG : w767388 G) (b : ℕ) {i j : ℕ} (hij : i ≤ j) :
    G^[i] b ≤ G^[j] b :=
  hG.1.monotone_iterate_of_le_map (by have := w799702 hG b; omega) hij

private theorem w534035 (hG : w767388 G) {x b k : ℕ} (hx : x ≤ G^[k] b) :
    G x ≤ G^[k + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem w634731 (hG : w767388 G) {x y b k : ℕ} (hx : x ≤ G^[k] b)
    (hy : y ≤ G^[k] b) :
    x + y ≤ G^[k + 1] b := by
  rw [Function.iterate_succ_apply']
  have := w914967 hG (G^[k] b)
  nlinarith

private theorem w907253 (hG : w767388 G) {x y b k : ℕ} (hx : x ≤ G^[k] b)
    (hy : y ≤ G^[k] b) :
    x * y ≤ G^[k + 1] b := by
  rw [Function.iterate_succ_apply']
  have := w914967 hG (G^[k] b)
  have := Nat.mul_le_mul hx hy
  nlinarith

private theorem w192597 (hG : w767388 G) (n : ℕ) : n.factorial ≤ G n :=
  calc n.factorial ≤ n ^ n := Nat.factorial_le_pow n
    _ ≤ (n + 2) ^ n := Nat.pow_le_pow_left (by omega) n
    _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G n := hG.2 n

private theorem w716011 (hG : w767388 G) {g b : ℕ} (hg : g ≤ b) :
    g + 1 ≤ G^[1] b ∧ G (w983284 G g) ≤ G^[5] b ∧ w486657 G g ≤ G^[6] b := by
  have h1 : g + 1 ≤ G^[1] b := by
    have := w799702 hG g
    have := hG.1 hg
    simp only [Function.iterate_one]
    omega
  have h4 : w983284 G g ≤ G^[4] b := by
    unfold w983284
    rw [show 4 = 3 + 1 from rfl, Function.iterate_add_apply]
    exact hG.1.iterate 3 h1
  have h5 : G (w983284 G g) ≤ G^[5] b := w534035 hG h4
  refine ⟨h1, h5, ?_⟩
  exact w907253 hG (h1.trans (w496146 hG b (by omega))) h5

private theorem w692684 (hG : w767388 G) {g d b : ℕ} (hg : g ≤ b) (hd : d ≤ b) :
    G (w486657 G g + d) + (d * G (w983284 G g) + 2 * d * (G (w983284 G g)).factorial) ≤
      G^[9] b := by
  obtain ⟨-, h5, w911673⟩ := w716011 hG hg
  have w638617 : d ≤ G^[5] b := hd.trans (w496146 hG b (Nat.zero_le 5))
  have w004968 : d ≤ G^[6] b := hd.trans (w496146 hG b (Nat.zero_le 6))
  have hf : (G (w983284 G g)).factorial ≤ G^[6] b :=
    (w192597 hG _).trans (w534035 hG h5)
  have w682118 : 2 * d ≤ G^[6] b := by
    rw [two_mul]
    exact w634731 hG w638617 w638617
  have hdn : d * G (w983284 G g) ≤ G^[7] b :=
    (w907253 hG w638617 h5).trans (w496146 hG b (by omega))
  have w641150 : 2 * d * (G (w983284 G g)).factorial ≤ G^[7] b := w907253 hG w682118 hf
  have hsum : d * G (w983284 G g) + 2 * d * (G (w983284 G g)).factorial ≤ G^[8] b :=
    w634731 hG hdn w641150
  have hs : G (w486657 G g + d) ≤ G^[8] b :=
    w534035 hG (w634731 hG w911673 w004968)
  exact w634731 hG hs hsum

private theorem w678470 (d N : ℕ) :
    (d : ℝ) * N + 2 * d * Real.log (N.factorial : ℝ) ≤ (d : ℝ) * N + 2 * d * (N.factorial : ℝ) := by
  have hpos : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have w463900 := Real.log_le_sub_one_of_pos hpos
  have hd : (0 : ℝ) ≤ 2 * d := by positivity
  nlinarith

theorem w169921 (hG : w767388 G) (e : ℕ → ℕ → ℕ) (g d : ℕ) :
    g + 1 ≤ w983284 G g ∧ G (G (G g)) ≤ w983284 G g ∧ 0 < G (w983284 G g) ∧ G (w983284 G g) ≤ w486657 G g ∧
      (g + 1) * G (w983284 G g) ≤ w486657 G g + 1 ∧ e (w486657 G g) d ≤ w470679 G e g d ∧
      G (w983284 G g) ≤ w470679 G e g d := by
  have hc : ∀ c, c + 2 ≤ G c := w799702 hG
  have hi : g + 1 ≤ w983284 G g := by
    have := w496146 hG (g + 1) (Nat.zero_le 3)
    simpa [w983284] using this
  have h3 : G (G (G g)) ≤ w983284 G g := by
    have : G^[3] g ≤ G^[3] (g + 1) := hG.1.iterate 3 (Nat.le_succ g)
    simpa [w983284] using this
  have hp : 0 < G (w983284 G g) := by have := hc (w983284 G g); omega
  have h12 : G (w983284 G g) ≤ w486657 G g := by
    unfold w486657
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos g)
  refine ⟨hi, h3, hp, h12, ?_, Nat.le_add_right _ _, ?_⟩
  · unfold w486657; omega
  · unfold w470679
    have : w983284 G g ≤ w486657 G g := by have := hc (w983284 G g); omega
    have := hG.1 this
    omega

theorem w153746 {H X S E₀ : ℝ} {g a b d : ℕ} (hH : 0 ≤ H) (ha : 0 < a) (hab : (g + 1) * a ≤ b + 1)
    (w674471 : H ≤ a * (X + d * a)) (hS : S ≤ 1 / (b + 1) * H + E₀) : S ≤ 1 / (g + 1) * X + (E₀ + d * a) := by
  have hb : (0 : ℝ) < (g + 1) * a := by positivity
  have hab' : ((g + 1 : ℕ) : ℝ) * a ≤ (b + 1 : ℕ) := by exact_mod_cast hab
  push_cast at hab'
  have hb1 : (0 : ℝ) < b + 1 := by linarith
  have hda : (0 : ℝ) ≤ d * a := by positivity
  have h1 : 1 / (b + 1) * H ≤ 1 / ((g + 1) * a) * H := by
    apply mul_le_mul_of_nonneg_right _ hH
    exact one_div_le_one_div_of_le hb hab'
  have h2 : 1 / ((g + 1) * a) * H ≤ 1 / (g + 1) * X + d * a / (g + 1) := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hb]
    have : (1 / (g + 1 : ℝ) * X + d * a / (g + 1)) * ((g + 1) * a) = a * (X + d * a) := by
      field_simp
    rw [this]; exact w674471
  have h3 : d * a / (g + 1 : ℝ) ≤ d * a := div_le_self hda (by linarith)
  linarith

theorem w418859 {G' : ℕ → ℕ} (h : Lift G G') (g d : ℕ) :
    G (w470679 G (w300917 G) g d) ≤ w300917 G' g d ∧ ∀ L : ℝ, 0 ≤ L →
      L + G (w486657 G g + d) + (d * G (w983284 G g) + 2 * d * Real.log (G (w983284 G g)).factorial) ≤
        L + G' (g + d) := by
  have hG := h.1
  have hb : G^[9] (g + d) ≤ G' (g + d) := (w496146 hG _ (by omega)).trans (h.2 _)
  refine ⟨?_, fun L _ => ?_⟩
  · obtain ⟨-, -, w911673⟩ := w716011 hG (Nat.le_add_right g d)
    have w004968 : d ≤ G^[6] (g + d) :=
      (Nat.le_add_left d g).trans (w496146 hG _ (Nat.zero_le 6))
    have w376869 : G (w486657 G g + d) ≤ G^[8] (g + d) :=
      w534035 hG (w634731 hG w911673 w004968)
    have w820765 : G (w486657 G g) ≤ G^[8] (g + d) :=
      (w534035 hG w911673).trans (w496146 hG _ (by omega))
    have w754179 := w534035 hG (w634731 hG w376869 w820765)
    unfold w470679 w300917
    exact w754179.trans ((w496146 hG _ (by omega)).trans (h.2 _))
  · have hn := (w692684 hG (Nat.le_add_right g d) (Nat.le_add_left d g)).trans hb
    have hn' := (Nat.cast_le (α := ℝ)).2 hn
    have hE := w678470 d (G (w983284 G g))
    push_cast at hn'
    linarith

theorem w098487 {G' : ℕ → ℕ} (h : Lift G G') (g d : ℕ) :
    G (w470679 G (fun g _ => G g) g d) ≤ G' g ∧ ∀ L : ℝ, 0 ≤ L →
      G (w486657 G g + d) * (1 + L) + (d * G (w983284 G g) + 2 * d * Real.log (G (w983284 G g)).factorial) ≤
        G' (g + d) * (1 + L) := by
  have hG := h.1
  refine ⟨?_, fun L hL => ?_⟩
  · obtain ⟨-, -, w911673⟩ := w716011 hG (le_refl g)
    have h7 : G (w486657 G g) ≤ G^[7] g := w534035 hG w911673
    have w004267 := w534035 hG (w634731 hG h7 h7)
    unfold w470679
    exact w004267.trans ((w496146 hG _ (by omega)).trans (h.2 _))
  · have hb : G^[9] (g + d) ≤ G' (g + d) := (w496146 hG _ (by omega)).trans (h.2 _)
    have hn := (w692684 hG (Nat.le_add_right g d) (Nat.le_add_left d g)).trans hb
    have hn' := (Nat.cast_le (α := ℝ)).2 hn
    have hE := w678470 d (G (w983284 G g))
    have w463900 : 0 ≤ Real.log ((G (w983284 G g)).factorial : ℝ) := Real.log_natCast_nonneg _
    push_cast at hn'
    have w076856 : (0 : ℝ) ≤
        d * G (w983284 G g) + 2 * d * Real.log ((G (w983284 G g)).factorial : ℝ) := by
      positivity
    nlinarith

end w439130.v875870.w753611
