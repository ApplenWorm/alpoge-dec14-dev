import P.M95274

noncomputable section
namespace w439130.w208215
open Classical w439130.w469703 w439130.w057554

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [w972389 K t]
local notation "ι" => algebraMap K F
local notation "A" => w321541 K t
local notation "T" => v594492 K t

def o153732 (g : A) : ℝ := v885041 K t g
def w354531 (k : ℕ) (g : A) : Prop := (g : F) ∈ w176095 K t k
def w484959 (c : K) (h : ‖c‖ ≤ 1) : A := ⟨ι c, (w458825 c).le.trans h⟩
variable {f g c : w321541 K t} {r s : ℝ} {j k : ℕ}
theorem w210522 (c : K) (h : ‖c‖ ≤ 1) : w915899 (w484959 c h : A) := ⟨c, rfl⟩
theorem w217305 (c : K) (h : ‖c‖ ≤ 1) : o153732 (w484959 c h : A) = ‖c‖ := w458825 c
theorem w267802 (g : A) : 0 ≤ o153732 g := w625462 _
theorem w240676 (g : A) : o153732 g ≤ 1 := g.2
theorem w276962 : o153732 (1 : A) = 1 := w688735
theorem w652520 : o153732 (0 : A) = 0 := w016002
theorem w534527 (g : A) : o153732 (-g) = o153732 g := w469098 _
theorem w627039 (g : A) (n : ℕ) : o153732 (g ^ n) = o153732 g ^ n := w054214 _ n
theorem w949011 (h : g ≠ 0) : 0 < o153732 g := lt_of_not_ge fun a => h (Subtype.ext (w299319 a))
theorem w731569 (h : 0 < o153732 g) : g ≠ 0 := by rintro rfl; exact h.ne' w652520
theorem w922447 (f g : A) : o153732 (f * g) ≤ o153732 f * o153732 g := w222806 _ _
theorem w597236 (f g : A) : o153732 (f * g) ≤ o153732 f := (w922447 f g).trans (mul_le_of_le_one_right (w267802 f) (w240676 g))
theorem w553154 (f g : A) : o153732 (f * g) ≤ o153732 g := mul_comm g f ▸ w597236 g f
theorem w317951 (a : o153732 f ≤ r) (b : o153732 g ≤ r) : o153732 (f + g) ≤ r := ad a b
theorem w155057 (a : o153732 f < r) (b : o153732 g < r) : o153732 (f + g) < r := w653472 a b
theorem w761099 (a : o153732 f ≤ r) (b : o153732 g ≤ r) : o153732 (f - g) ≤ r := w582664 a b
theorem w376164 (a : o153732 f < r) (b : o153732 g < r) : o153732 (f - g) < r := w439038 a b
theorem w369974 (a : o153732 (f - g) < o153732 g) : o153732 f = o153732 g := by
  refine le_antisymm (by simpa using w317951 a.le (le_refl (o153732 g))) (le_of_not_gt fun b => ?_)
  simpa using w376164 b a
theorem w915899.w922447 (h : w915899 c) (g : A) : o153732 (c * g) = o153732 c * o153732 g := by
  obtain ⟨k, e⟩ := h
  show v885041 K t (c * g) = v885041 K t c * v885041 K t g
  rw [e, w504797, w458825]
theorem w915899.v269580 (h : w915899 c) (h0 : c ≠ 0) (a : o153732 g < 1) : o153732 (c * g) < o153732 c := by
  rw [h.w922447]; exact mul_lt_of_lt_one_right (w949011 h0) a
theorem w915899.w815567 (h : w915899 c) (a : o153732 (c * g) < o153732 c) : o153732 g < 1 := by
  rw [h.w922447] at a; exact lt_of_not_ge fun b => a.not_ge (le_mul_of_one_le_right (w267802 c) b)
theorem w915899.v480196 (a : w915899 f) : w915899 (-f) := by obtain ⟨c, a⟩ := a; exact ⟨-c, by simp [a]⟩
theorem w915899.v665726 : w915899 (0 : A) := ⟨0, by simp⟩
theorem w915899.v284890 (n : ℕ) [n.AtLeastTwo] : w915899 (OfNat.ofNat n : A) :=
  ⟨OfNat.ofNat n, by rw [map_ofNat]; exact map_ofNat (w321541 K t).subtype n⟩
theorem w534279 : o153732 (2 : A) = ‖(2 : K)‖ := by
  rw [← w980116 (t := t)]; exact congrArg _ (map_ofNat (w321541 K t).subtype 2)
theorem w407853 (g : A) : ∃ c : A, w915899 c ∧ o153732 c = o153732 g := by
  obtain ⟨c, e⟩ := w060839 (K := K) (t := t) g
  exact ⟨w484959 c (e ▸ g.2), w210522 _ _, (w217305 _ _).trans e.symm⟩
theorem w334567 (f g : A) : ∃ c : A, w915899 c ∧ o153732 c = max (o153732 f) (o153732 g) := by
  rcases max_choice (o153732 f) (o153732 g) with a | a <;> rw [a] <;> exact w407853 _
theorem w915899.v375454 (h : w915899 c) (a : o153732 g ≤ o153732 c) : ∃ r, g = c * r ∧ (w915899 g → w915899 r) ∧ ∀ k, w354531 k g → w354531 k r := by
  rcases eq_or_ne c 0 with rfl | h0
  · have : g = 0 := Subtype.ext (w299319 (a.trans w652520.le))
    exact ⟨g, by rw [this, mul_zero], id, fun _ => id⟩
  have p := w949011 h0
  obtain ⟨k, e⟩ := h
  have e' : o153732 c = ‖k‖ := by rw [o153732, e, w458825]
  have w450000 : ι k ≠ 0 := e ▸ fun z => h0 (Subtype.ext z)
  refine ⟨⟨g / ι k, ?_⟩, Subtype.ext ?_, fun ⟨b, hb⟩ => ⟨b / k, ?_⟩, fun _ h => w176095.v964276 h k⟩
  · show v885041 K t _ ≤ 1
    rw [w391320, ← e', div_le_one p]; exact a
  · show (g : F) = c * (g / ι k)
    rw [e, mul_div_cancel₀ _ w450000]
  · show (g : F) / ι k = _
    rw [hb, map_div₀]
theorem w915899.v485831 [IsAlgClosed K] (h : w915899 c) {n : ℕ} (hn : 0 < n) : ∃ r : A, w915899 r ∧ r ^ n = c := by
  obtain ⟨k, e⟩ := h
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq k hn
  have : ‖b‖ ^ n ≤ 1 := by rw [← norm_pow, hb, ← w458825 (t := t), ← e]; exact c.2
  refine ⟨w484959 b ((pow_le_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 this), w210522 _ _, Subtype.ext ?_⟩
  show (ι b) ^ n = c
  rw [← map_pow, hb, e]
theorem w354531.v990159 (h : w915899 c) : w354531 0 c := by obtain ⟨k, e⟩ := h; rw [w354531, e]; exact w176095.c k
theorem w354531.v594492 : w354531 1 T := w176095.v594492
theorem w354531.mono (a : w354531 j g) (e : j ≤ k) : w354531 k g := w176095.mono a e
theorem w354531.add (a : w354531 j f) (b : w354531 k g) : w354531 (max j k) (f + g) := w176095.add a b
theorem w354531.v121055 (a : w354531 j f) (b : w354531 k g) : w354531 (max j k) (f - g) := w176095.v121055 a b
theorem w354531.v480196 (a : w354531 j f) : w354531 j (-f) := w176095.v480196 a
theorem w354531.mul (a : w354531 j f) (b : w354531 k g) : w354531 (j + k) (f * g) := w176095.mul a b
theorem w354531.pow (a : w354531 j f) (n : ℕ) : w354531 (j * n) (f ^ n) := w176095.pow a n
macro "cn" : tactic => `(tactic| (repeat' with_reducible first | assumption | exact w915899.v122109 | exact w915899.v665726 | apply w915899.add | apply w915899.v121055 | apply w915899.v480196 | apply w915899.mul | apply w915899.pow | exact w915899.v284890 _))
macro "gg" : tactic => `(tactic| ((with_reducible apply w354531.mono); (focus (repeat' with_reducible first | exact w354531.v990159 (by assumption) | assumption | exact w354531.v594492 | exact w354531.v990159 w915899.v122109 | apply w354531.add | apply w354531.v121055 | apply w354531.v480196 | apply w354531.mul | apply w354531.pow | exact w354531.v990159 (w915899.v284890 _))); decide))

theorem v035323.z (R : v035323 K t) (a : o153732 g < 1) (x : R.V) : R.ρ x g = 0 := (R.ker g).1 a x
theorem v035323.nz (R : v035323 K t) (h : w915899 c) (a : o153732 c = 1) (x : R.V) : R.ρ x c ≠ 0 := fun z => (R.w193935 c h x z).ne a
theorem v142819 (hr : 0 < r) : ∃ (B : Type) (_ : CommRing B) (φ : A →+* B), ∀ g, φ g = 0 ↔ o153732 g < r :=
  ⟨A ⧸ w031389 K t r hr, inferInstance, Ideal.Quotient.mk _, fun _ => Ideal.Quotient.eq_zero_iff_mem⟩

theorem v010477 (R : v035323 K t) {n : ℕ} (f : Fin n → A) (x : R.V)
    (h : ∀ a : Fin n → R.κ x, (∀ i, a i ∈ (R.G x).C) → ∑ i, a i * R.ρ x (f i) = 0 → ∀ i, a i = 0)
    (c : Fin n → K) (i : Fin n) : ‖c i‖ ≤ v885041 K t (∑ i, ι (c i) * f i) := by
  haveI : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨m, hm⟩ := Finite.exists_max fun i => ‖c i‖
  refine (hm i).trans (le_of_not_gt fun b => ?_)
  have p : 0 < ‖c m‖ := (w625462 _).trans_lt b
  have q : ∀ i, ‖c i / c m‖ ≤ 1 := fun i => by rw [norm_div, div_le_one p]; exact hm i
  have e : o153732 (∑ i, w484959 _ (q i) * f i) < 1 := by
    have : ((∑ i, w484959 _ (q i) * f i : A) : F) = (∑ i, ι (c i) * f i) / ι (c m) := by
      rw [AddSubmonoidClass.coe_finset_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by
        show ι (c i / c m) * f i = _
        rw [map_div₀]; ring
    rw [o153732, this, w391320, div_lt_one p]; exact b
  have := R.z e x
  rw [map_sum] at this
  refine R.nz (w210522 _ (q m)) ?_ x (h _ (fun i => v035323.v337716 (w210522 _ (q i)) x) (by simpa only [map_mul] using this) m)
  rw [w217305, div_self (norm_pos_iff.1 p), norm_one]
theorem w912651 (R : v035323 K t) {n : ℕ} (f : Fin n → A) (x : R.V)
    (h : ∀ a : Fin n → R.κ x, (∀ i, a i ∈ (R.G x).C) → ∑ i, a i * R.ρ x (f i) = 0 → ∀ i, a i = 0)
    (c : Fin n → A) (hc : ∀ i, w915899 (c i)) (i : Fin n) : o153732 (c i) ≤ o153732 (∑ i, c i * f i) := by
  choose k hk using hc
  have := v010477 R f x h k i
  rw [o153732, o153732, hk, w458825, AddSubmonoidClass.coe_finset_sum]
  simpa only [MulMemClass.coe_mul, hk] using this
theorem opt [IsAlgClosed K] (h2 : ‖(2 : K)‖ = 1 / 2) (hS : Spec K t) (R : v035323 K t) {n : ℕ} (f : Fin n → A)
    (hf : ∀ i, w354531 k (f i)) (x : R.V)
    (h : ∀ a : Fin n → R.κ x, (∀ i, a i ∈ (R.G x).C) → ∑ i, a i * R.ρ x (f i) = 0 → ∀ i, a i = 0) (hg : w354531 k g) :
    ∃ c : Fin n → A, (∀ i, w915899 (c i) ∧ o153732 (c i) ≤ o153732 g) ∧ ∀ (π s : A) (c' : Fin n → A), w915899 π → π ≠ 0 →
      g - ∑ i, c i * f i = π * s → (∀ i, w915899 (c' i)) → o153732 (s - ∑ i, c' i * f i) < 1 → o153732 s < 1 := by
  obtain ⟨c, hc⟩ := hS.opt k n (fun i => f i) g hg (fun i => ⟨hf i, w351345 (f i).2⟩)
    fun c a i => (v010477 R f x h c i).trans_lt (a.v885041 h2 one_pos)
  have b : ∀ i, ‖c i‖ ≤ o153732 g := fun i => le_of_not_gt fun a => by
    have p : 0 < ‖c i‖ := (w267802 g).trans_lt a
    have := hc (c i) (fun j => -c j / c i) (w376073 (by
      have : ((g : F) - ∑ j, ι (c j) * f j) / ι (c i) - ∑ j, ι (-c j / c i) * f j = g / ι (c i) := by
        simp only [map_div₀, map_neg, sub_div, Finset.sum_div, neg_div, neg_mul, Finset.sum_neg_distrib,
          div_mul_eq_mul_div]
        ring
      rw [this, w391320, div_lt_one p]; exact a)) i
    rw [norm_div, norm_neg, div_self p.ne'] at this; exact this.false
  refine ⟨fun i => w484959 (c i) ((b i).trans (w240676 g)), fun i => ⟨w210522 _ _, (w217305 _ _).le.trans (b i)⟩, ?_⟩
  rintro π s c' ⟨p, hp⟩ h0 e hc' a
  choose k hk using hc'
  have p0 : ι p ≠ 0 := hp ▸ fun z => h0 (Subtype.ext z)
  have e' : (g : F) - ∑ j, ι (c j) * f j = ι p * s := by
    have := congrArg Subtype.val e
    rw [AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finset_sum, MulMemClass.coe_mul, hp] at this
    exact this
  have := hc p k (w376073 (by
    rw [e', mul_div_cancel_left₀ _ p0]
    rw [o153732, AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finset_sum] at a
    simpa only [MulMemClass.coe_mul, hk] using a))
  have z : o153732 (∑ i, c' i * f i) < 1 := (R.ker _).2 fun x => by
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => by
      rw [map_mul, R.z (g := c' i) (by rw [o153732, hk, w458825]; exact this i), zero_mul]
  simpa using w155057 a z

end w439130.w208215
