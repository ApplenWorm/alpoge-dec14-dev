import P.M19956

noncomputable section
namespace w439130.w208215
open Classical w439130.w469703 w439130.w057554

variable (K : Type) {F : Type} [NormedField K] [Field F] [Algebra K F]
local notation "ι" => algebraMap K F

class w972389 (t : F) : Prop where
  ex : ∀ g, ∃ c : K, (∀ w ∈ v878938 K t, w g ≤ w (ι c)) ∧ ∃ w ∈ v878938 K t, w g = w (ι c)

variable {K} in
theorem Frame.w795022 {D : Derivation K F F} {t : F} (Φ : Frame D t) : w972389 K t := ⟨fun g => by
  haveI := Φ.finite
  haveI : Nonempty Φ.V := ⟨Φ.root⟩
  choose c hc using fun x => (Φ.S x).scale g
  obtain ⟨x, hx⟩ := Finite.exists_max fun x => ‖c x‖
  refine ⟨c x, fun w hw => ?_, _, Φ.w290733 x, hc x⟩
  obtain ⟨y, hy⟩ := Φ.w069986 w hw
  exact (hy _ _).1 ((hc y).le.trans (((Φ.w290733 y).1 _ _).2 (hx y)))⟩

variable (t : F) [h : w972389 K t]
def v885041 (g : F) : ℝ := ‖(h.ex g).choose‖
variable {K t}
theorem w060839 (g : F) : ∃ c : K, v885041 K t g = ‖c‖ := ⟨_, rfl⟩
theorem w625462 (g : F) : 0 ≤ v885041 K t g := norm_nonneg _
theorem w420102 {g : F} {c : K} : v885041 K t g ≤ ‖c‖ ↔ ∀ w ∈ v878938 K t, w g ≤ w (ι c) := by
  obtain ⟨h1, w, hw, e⟩ := (h.ex g).choose_spec
  exact ⟨fun a v w573381 => (h1 v w573381).trans ((w573381.1 _ _).2 a), fun a => (hw.1 _ _).1 (e ▸ a w hw)⟩
theorem w861382 {g : F} {c : K} : v885041 K t g < ‖c‖ ↔ ∀ w ∈ v878938 K t, w g < w (ι c) := by
  obtain ⟨h1, w, hw, e⟩ := (h.ex g).choose_spec
  refine ⟨fun a v w573381 => (h1 v w573381).trans_lt (lt_of_not_ge fun b => a.not_ge ((w573381.1 _ _).1 b)), fun a => ?_⟩
  exact lt_of_not_ge fun b => (a w hw).not_ge (e ▸ (hw.1 _ _).2 b)
theorem w931542 {g : F} : v885041 K t g ≤ 1 ↔ ∀ w ∈ v878938 K t, w g ≤ 1 := by simpa using w420102 (g := g) (c := (1 : K))
theorem w575303 {g : F} : v885041 K t g < 1 ↔ ∀ w ∈ v878938 K t, w g < 1 := by simpa using w861382 (g := g) (c := (1 : K))
theorem w458825 (c : K) : v885041 K t (ι c) = ‖c‖ := by
  obtain ⟨-, w, hw, -⟩ := (h.ex 0).choose_spec
  exact le_antisymm (w420102.2 fun _ _ => le_rfl) (le_of_not_gt fun a => (w861382.1 a w hw).false)
theorem w016002 : v885041 K t 0 = 0 := by simpa using w458825 (t := t) (0 : K)
theorem w688735 : v885041 K t 1 = 1 := by simpa using w458825 (t := t) (1 : K)
theorem w980116 : v885041 K t 2 = ‖(2 : K)‖ := by simpa [map_ofNat] using w458825 (t := t) (2 : K)
theorem w299319 {g : F} (e : v885041 K t g ≤ 0) : g = 0 := by
  obtain ⟨-, w, hw, -⟩ := (h.ex 0).choose_spec
  simpa using w420102 (c := (0 : K)).1 (by simpa using e) w hw
theorem w469098 (g : F) : v885041 K t (-g) = v885041 K t g := by
  obtain ⟨c, e⟩ := w060839 (K := K) (t := t) g
  obtain ⟨c', e'⟩ := w060839 (K := K) (t := t) (-g)
  exact le_antisymm (e ▸ w420102.2 fun w hw => by simpa using w420102.1 e.le w hw)
    (e' ▸ w420102.2 fun w hw => by simpa using w420102.1 e'.le w hw)
theorem w784546 (f g : F) : v885041 K t (f + g) ≤ max (v885041 K t f) (v885041 K t g) := by
  obtain ⟨c, e⟩ : ∃ c : K, max (v885041 K t f) (v885041 K t g) = ‖c‖ := by
    rcases max_choice (v885041 K t f) (v885041 K t g) with a | a <;> rw [a] <;> exact w060839 _
  rw [e]
  exact w420102.2 fun w hw => w.map_add_le (w420102.1 (e ▸ le_max_left _ _) w hw) (w420102.1 (e ▸ le_max_right _ _) w hw)
theorem w222806 (f g : F) : v885041 K t (f * g) ≤ v885041 K t f * v885041 K t g := by
  obtain ⟨c, e⟩ := w060839 (K := K) (t := t) f
  obtain ⟨c', e'⟩ := w060839 (K := K) (t := t) g
  rw [e, e', ← norm_mul]
  exact w420102.2 fun w hw => by
    rw [map_mul, map_mul, map_mul]; exact mul_le_mul' (w420102.1 e.le w hw) (w420102.1 e'.le w hw)
theorem w054214 (f : F) (n : ℕ) : v885041 K t (f ^ n) = v885041 K t f ^ n := by
  obtain ⟨h1, w, hw, e⟩ := (h.ex f).choose_spec
  show _ = ‖_‖ ^ n
  rw [← norm_pow]
  refine le_antisymm (w420102.2 fun v w573381 => ?_) (le_of_not_gt fun a => ?_)
  · rw [map_pow, map_pow, map_pow]; exact pow_le_pow_left' (h1 v w573381) n
  · have := w861382.1 a w hw
    rw [map_pow, map_pow, map_pow, ← e] at this; exact this.false
theorem w504797 (c : K) (g : F) : v885041 K t (ι c * g) = ‖c‖ * v885041 K t g := by
  refine le_antisymm (by simpa [w458825] using w222806 (K := K) (t := t) (ι c) g) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using w625462 _
  · have := w222806 (K := K) (t := t) (ι c⁻¹) (ι c * g)
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul, w458825, norm_inv] at this
    rwa [← le_inv_mul_iff₀ (norm_pos_iff.2 hc)]
theorem w391320 (c : K) (g : F) : v885041 K t (g / ι c) = v885041 K t g / ‖c‖ := by
  rw [div_eq_inv_mul, ← map_inv₀, w504797, norm_inv, div_eq_inv_mul]
theorem w746692 : v885041 K t t ≤ 1 := w931542.2 fun w hw => by
  have := hw.2 Polynomial.X
  simp at this; exact this.le
theorem w351345 {g : F} {r : ℝ} (a : v885041 K t g ≤ r) : Le K t g r := fun w hw _ hc => w420102.1 (a.trans hc) w hw
theorem w376073 {g : F} {r : ℝ} (a : v885041 K t g < r) : v574918 K t g r := ⟨_, a, w351345 le_rfl⟩
theorem Le.v885041 {g : F} {c : K} (a : Le K t g ‖c‖) : v885041 K t g ≤ ‖c‖ := w420102.2 fun w hw => a w hw c le_rfl
theorem Le.w743370 {g : F} (a : Le K t g 1) : w208215.v885041 K t g ≤ 1 := by simpa using Le.v885041 (c := (1 : K)) (by simpa using a)

omit h in
theorem w996636 [IsAlgClosed K] (h2 : ‖(2 : K)‖ = 1 / 2) {x : ℝ} (hx : x < 1) : ∃ u : K, x ≤ ‖u‖ ∧ ‖u‖ < 1 := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hx
  have n0 : n ≠ 0 := by rintro rfl; norm_num at hn
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (2 : K) (Nat.pos_of_ne_zero n0)
  have e : ‖u‖ ^ n = 1 / 2 := by rw [← norm_pow, hu, h2]
  exact ⟨u, (lt_of_pow_lt_pow_left₀ n (norm_nonneg _) (e ▸ hn)).le,
    (pow_lt_one_iff_of_nonneg (norm_nonneg _) n0).1 (by rw [e]; norm_num)⟩
theorem Le.w249270 [IsAlgClosed K] (h2 : ‖(2 : K)‖ = 1 / 2) {g : F} {r : ℝ} (a : Le K t g r) :
    w208215.v885041 K t g ≤ max r 0 := by
  by_contra b
  obtain ⟨c, e⟩ := w060839 (K := K) (t := t) g
  rw [e, not_le, max_lt_iff] at b
  obtain ⟨u, u1, w780697⟩ := w996636 h2 ((div_lt_one b.2).2 b.1)
  have := w420102.2 fun w hw => a w hw (u * c) (by rw [norm_mul]; exact (div_le_iff₀ b.2).1 u1)
  rw [e, norm_mul] at this; nlinarith [b.2]
theorem v574918.v885041 [IsAlgClosed K] (h2 : ‖(2 : K)‖ = 1 / 2) {g : F} {r : ℝ} (hr : 0 < r) (a : v574918 K t g r) :
    w208215.v885041 K t g < r := by
  obtain ⟨r', h1, h3⟩ := a
  exact (h3.w249270 h2).trans_lt (max_lt h1 hr)
omit h in
theorem w719270 (h2 : ‖(2 : K)‖ = 1 / 2) {c : K} (hc : c ^ 16 = 2) (m : ℕ) (q : ℝ) (hq : q = m / 16) :
    v836415 q = ‖c ^ m‖ := by
  have e : ‖c‖ = (2 : ℝ) ^ (-(1 / 16 : ℝ)) := by
    refine (pow_left_inj₀ (norm_nonneg _) (by positivity) (by norm_num : 16 ≠ 0)).1 ?_
    rw [← norm_pow, hc, h2, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [norm_pow, e, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), v836415, hq]; congr 1; ring

theorem ad {f g : F} {r : ℝ} (a : v885041 K t f ≤ r) (b : v885041 K t g ≤ r) : v885041 K t (f + g) ≤ r := (w784546 f g).trans (max_le a b)
theorem w653472 {f g : F} {r : ℝ} (a : v885041 K t f < r) (b : v885041 K t g < r) : v885041 K t (f + g) < r :=
  (w784546 f g).trans_lt (max_lt a b)
theorem w582664 {f g : F} {r : ℝ} (a : v885041 K t f ≤ r) (b : v885041 K t g ≤ r) : v885041 K t (f - g) ≤ r := by
  rw [sub_eq_add_neg]; exact ad a (by rwa [w469098])
theorem w439038 {f g : F} {r : ℝ} (a : v885041 K t f < r) (b : v885041 K t g < r) : v885041 K t (f - g) < r := by
  rw [sub_eq_add_neg]; exact w653472 a (by rwa [w469098])
theorem w222759 {f g : F} {r s : ℝ} (a : v885041 K t f ≤ r) (b : v885041 K t g ≤ s) : v885041 K t (f * g) ≤ r * s :=
  (w222806 f g).trans (mul_le_mul a b (w625462 _) ((w625462 _).trans a))
theorem w857491 {f : F} {r : ℝ} (a : v885041 K t f ≤ r) (n : ℕ) : v885041 K t (f ^ n) ≤ r ^ n := by
  rw [w054214]; exact pow_le_pow_left₀ (w625462 _) a n

variable (K t)
def w321541 : Subring F where
  carrier := {g | v885041 K t g ≤ 1}
  mul_mem' a b := by simpa using w222759 a b
  one_mem' := w688735.le
  add_mem' a b := ad a b
  zero_mem' := w016002.le.trans zero_le_one
  neg_mem' a := (w469098 _).le.trans a
def w031389 (r : ℝ) (hr : 0 < r) : Ideal (w321541 K t) where
  carrier := {g | v885041 K t g < r}
  add_mem' a b := w653472 a b
  zero_mem' := w016002.le.trans_lt hr
  smul_mem' c x a := lt_of_le_of_lt (by simpa using w222759 c.2 (le_refl (v885041 K t (x : F)))) a
variable {K t}
theorem w531985 {r : ℝ} {hr : 0 < r} {g : w321541 K t} : g ∈ w031389 K t r hr ↔ v885041 K t g < r := Iff.rfl

omit h
theorem w176095.c (c : K) : ι c ∈ w176095 K t 0 := fun u hu => by
  rcases eq_or_ne (u (ι c)) 0 with e | e
  · simp [e]
  · have a := hu.1 (ι c); have b := hu.2 c
    obtain ⟨x, hx⟩ := WithZero.ne_zero_iff_exists.1 e
    rw [← hx] at a b ⊢
    simp [w553964, w875373] at a b
    have : x = 1 := by
      apply Multiplicative.toAdd.injective; apply ofLex.injective; ext <;> simp [a, b]
    simp [this]
theorem w176095.mono {g : F} {j k : ℕ} (a : g ∈ w176095 K t j) (e : j ≤ k) : g ∈ w176095 K t k :=
  fun u hu => (a u hu).trans (pow_le_pow_right' (le_max_left _ _) e)
theorem w176095.v594492 : t ∈ w176095 K t 1 := fun u _ => by simp
theorem w176095.v122109 : (1 : F) ∈ w176095 K t 0 := fun u _ => by simp
theorem w176095.mul {f g : F} {j k : ℕ} (a : f ∈ w176095 K t j) (b : g ∈ w176095 K t k) : f * g ∈ w176095 K t (j + k) :=
  fun u hu => by rw [map_mul, pow_add]; exact mul_le_mul' (a u hu) (b u hu)
theorem w176095.pow {f : F} {j : ℕ} (a : f ∈ w176095 K t j) (n : ℕ) : f ^ n ∈ w176095 K t (j * n) :=
  fun u hu => by rw [map_pow, pow_mul]; exact pow_le_pow_left' (a u hu) n
theorem w176095.add {f g : F} {j k : ℕ} (a : f ∈ w176095 K t j) (b : g ∈ w176095 K t k) : f + g ∈ w176095 K t (max j k) :=
  fun u hu => u.map_add_le (w176095.mono a (le_max_left _ _) u hu) (w176095.mono b (le_max_right _ _) u hu)
theorem w176095.v121055 {f g : F} {j k : ℕ} (a : f ∈ w176095 K t j) (b : g ∈ w176095 K t k) : f - g ∈ w176095 K t (max j k) :=
  fun u hu => u.map_sub_le (w176095.mono a (le_max_left _ _) u hu) (w176095.mono b (le_max_right _ _) u hu)
theorem w176095.v480196 {f : F} {j : ℕ} (a : f ∈ w176095 K t j) : -f ∈ w176095 K t j := fun u hu => by simpa using a u hu
theorem w176095.v964276 {f : F} {j : ℕ} (a : f ∈ w176095 K t j) (c : K) : f / ι c ∈ w176095 K t j := by
  rw [div_eq_mul_inv, ← map_inv₀]; exact w176095.mul a (w176095.c _)
theorem w176095.v284890 (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : F) ∈ w176095 K t 0 := by
  simpa [map_ofNat] using w176095.c (t := t) (OfNat.ofNat n : K)

macro "w672876" : tactic => `(tactic| ((with_reducible apply w176095.mono); (focus (repeat' with_reducible first | assumption | exact w176095.v594492 | exact w176095.c _ | exact w176095.v122109 | apply w176095.add | apply w176095.v121055 | apply w176095.v480196 | apply w176095.v964276 | apply w176095.mul | apply w176095.pow | exact w176095.v284890 _)); decide))

example (s : F) (c : K) (hs : s ∈ w176095 K t 1) : ι c ^ 2 * s * t ^ 2 + 3 * (s - 1) / ι c ∈ w176095 K t 3 := by w672876

end w439130.w208215
