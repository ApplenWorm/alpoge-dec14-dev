module
public import P.M05165
public import P.M52767
public import P.M08859
public import P.M99550
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import P.M35996

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial Module w439130.w408040 w439130.V.w618655

namespace w121596

variable {k : Type} [Field k] {r : ℕ}

private theorem w465852 {R T σ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : σ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

private theorem w472723 {L : Type} [Field L] [Algebra k L] {M : ℕ} {c : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hc : ∀ l, (c l).IsHomogeneous M) (b : Fin (r + 1)) {x : Fin (r + 1) → L} (hb : x b ≠ 0)
    (w062432 : w398704 M c ∅ b x x = 0) (y : Fin (r + 1) → L) :
    w398704 M c ∅ b x y =
      ∑ l, aeval (fun j => x j / x b) (c l) * ((y l * x b - x l * y b) / x b ^ 2) := by
  have hx : x = x b • fun j => x j / x b := funext fun j => by
    simp only [Pi.smul_apply, smul_eq_mul]; field_simp
  have w000881 : ∀ l, aeval x (c l) = x b ^ M * aeval (fun j => x j / x b) (c l) := fun l => by
    conv_lhs => rw [hx]
    exact w465852 (hc l) _ _
  simp only [w398704, Finset.notMem_empty, if_false, mul_one] at w062432 ⊢
  rw [div_eq_zero_iff, or_iff_left (pow_ne_zero _ hb)] at w062432
  simp only [w000881] at w062432 ⊢
  have w306385 : ∑ l, aeval (fun j => x j / x b) (c l) * x l = 0 := by
    have : ∑ l, x b ^ M * aeval (fun j => x j / x b) (c l) * x l =
        x b ^ M * ∑ l, aeval (fun j => x j / x b) (c l) * x l := by
      rw [Finset.mul_sum]; simp only [mul_assoc]
    rw [this, mul_eq_zero, or_iff_right (pow_ne_zero _ hb)] at w062432
    exact w062432
  have hsplit : ∑ l, aeval (fun j => x j / x b) (c l) * ((y l * x b - x l * y b) / x b ^ 2) =
      (∑ l, aeval (fun j => x j / x b) (c l) * y l) / x b -
        y b / x b ^ 2 * ∑ l, aeval (fun j => x j / x b) (c l) * x l := by
    rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    field_simp
  rw [hsplit, w306385, mul_zero, sub_zero, Finset.sum_div]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  field_simp
  ring

private theorem w219562 {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (hρ : v178736 ρ) {L : Type}
    [Field L] [Algebra k L] {x y : Fin (r + 1) → L} (h : v732650 ρ x y) {b : Fin (r + 1)} (hb : x b ≠ 0) :
    v732650 ρ (fun j => x j / x b) (fun l => (y l * x b - x l * y b) / x b ^ 2) := by
  obtain ⟨hx0, hx⟩ := h
  have hsx : (fun j => x j / x b) = (x b)⁻¹ • x := funext fun j => by
    simp only [Pi.smul_apply, smul_eq_mul]; field_simp
  refine ⟨fun h0 => hb ?_, fun i => ?_⟩
  · have := congrFun h0 b
    simpa [hb] using this
  obtain ⟨e, he⟩ := hρ i
  have w280543 : ∑ l, x l * aeval x (pderiv l (ρ i)) = e * aeval x (ρ i) := by
    have := congrArg (aeval x) he.sum_X_mul_pderiv
    simpa [map_sum, nsmul_eq_mul] using this
  refine ⟨?_, ?_⟩
  · rw [hsx, w465852 he, (hx i).1, mul_zero]
  · have hd : ∀ l, (pderiv l (ρ i)).IsHomogeneous (e - 1) := fun l => he.pderiv (i := l)
    have hs : ∀ l, aeval (fun j => x j / x b) (pderiv l (ρ i)) = (x b)⁻¹ ^ (e - 1) * aeval x (pderiv l (ρ i)) :=
      fun l => by rw [hsx, w465852 (hd l)]
    simp only [hs]
    have h1 := (hx i).2
    have h2 : ∑ l, x l * aeval x (pderiv l (ρ i)) = 0 := by rw [w280543, (hx i).1, mul_zero]
    have : ∑ l, (y l * x b - x l * y b) / x b ^ 2 * ((x b)⁻¹ ^ (e - 1) * aeval x (pderiv l (ρ i))) =
        (x b)⁻¹ ^ (e - 1) / x b * ∑ l, y l * aeval x (pderiv l (ρ i)) -
          (x b)⁻¹ ^ (e - 1) * y b / x b ^ 2 * ∑ l, x l * aeval x (pderiv l (ρ i)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      field_simp
    rw [this, h1, h2, mul_zero, mul_zero, sub_zero]

private theorem w396686 {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : w473788 ρ) {L : Type}
    [Field L] [Algebra k L] {o : Fin (r + 1)} {x : Fin (r + 1) → L} (hx : ω.w402805 o x) (a : Fin ω.g) (D : L → L) :
    ω.v080867 a o x D = w398704 ω.M (ω.c a o) ∅ o x (fun l => D (x l)) := by
  simp [w473788.v080867, w398704, hx.2.1]

private theorem w936188 {L : Type} [Field L] [Algebra k L] (D : Derivation k L L) (x : Fin (r + 1) → L)
    (p : MvPolynomial (Fin (r + 1)) k) : D (aeval x p) = ∑ l, D (x l) * aeval x (pderiv l p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, Finset.mul_sum, pderiv_X,
      Pi.single_apply, map_add, mul_add, Finset.sum_add_distrib]
    simp [apply_ite, mul_comm, mul_left_comm]

private theorem w969213 {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {L : Type} [Field L] [Algebra k L]
    {x : Fin (r + 1) → L} (hx : x ≠ 0) (h : ∀ i, aeval x (ρ i) = 0) (D : Derivation k L L) :
    v732650 ρ x (fun l => D (x l)) :=
  ⟨hx, fun i => ⟨h i, by rw [← w936188, h i, map_zero]⟩⟩

end w121596

open w121596 in
theorem w055182 : w121596 := by
  intro w361493 hT G G' w513829 w252203 w720662 w277716 S hΛ K _ _ o ζ hζ g m n θ ρ₁ law hθ hex hmn w784983 w799057 w691115 hls w451795
  classical
  have hG : w767388 G := w513829.1
  have w922230 : Lift G G' := v383889.lift (i := 0) w513829
  have hint : ∀ {L : Type} [Field L] (y : Fin (S.r + 1) → L), y ≠ 0 → w728480 S.ω.Λ y := fun y hy => by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hy
    exact ⟨b, hΛ b, hb⟩
  have w512847 : ∀ y : Fin (S.r + 1) → S.E, y ≠ 0 → (∀ i, aeval y (ρ₁ i) = 0) → ∃ P : S.G.v294081 S.E, P.v753664 y :=
    fun y hy0 hy => w473788.v294081.w345183 S.homogeneous ((w030709 S hΛ w784983 w799057 hy0).2 hy) (hint y hy0)
  have w521167 : ∀ i, (ρ₁ i).totalDegree ≤ g := fun i => by
    obtain ⟨q, hq, he⟩ := w691115 i
    rw [← he]
    exact (w903625.w266553 θ q).trans hq.1
  have w169822 : ∀ j l, (law j l).totalDegree ≤ g := fun j l => by
    obtain ⟨q, hq, he⟩ := hls j l
    rw [← he]
    exact (w633062 θ q).trans hq.1
  obtain ⟨c, w613851, hcb⟩ := w720662 S g m n ρ₁ law hΛ w784983 w512847 (fun P Q x y _ _ hP hQ => w451795 P Q x y hP hQ) hmn w521167
    w169822
  set A := G^[2] g with hA
  have w091380 : G g + 2 ≤ A := hG.w188650 (G g)
  have hgA : g + 2 ≤ A := (hG.w188650 g).trans (hG.w188650 (G g) |>.trans' (by omega))
  have hA2 : (2 : ℝ) ≤ A := by exact_mod_cast (by omega : 2 ≤ A)
  have hfin : finrank ℚ S.k ≤ g := v259755 hθ hex
  have w840286 : S.r ≤ g := by omega
  have hsum := w425495 hG w252203.2.2.2.2.2.2.1 hθ hex hmn w691115 hls
  have hc1 : ∀ i b l, w913095 (c i b l) ≤ (A : ℝ) ^ (A + 13) := fun i b l => by
    refine (hcb i b l).2.trans ?_
    calc (G g : ℝ) * _ ≤ (G g : ℝ) * (A : ℝ) ^ (A + 12) := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
      _ ≤ (A : ℝ) * (A : ℝ) ^ (A + 12) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : G g ≤ A)) (by positivity)
      _ = (A : ℝ) ^ (A + 13) := by ring
  obtain ⟨c', w363983, w450624, w275438⟩ :=
    w622987 c (G g) ((A : ℝ) ^ (A + 13)) (by positivity) (fun i b l => (hcb i b l).1) hc1
  set g₂ := G^[5] g with hg₂
  have w848249 : A ≤ G^[4] g := hG.w324033 (by norm_num) le_rfl
  have w354342 : A + A + 15 ≤ G^[4] g := by
    have h1 : A + A ≤ G^[3] g := hG.v707039 (i := 2) le_rfl le_rfl
    have h2 : 15 ≤ G^[3] g := le_trans (by norm_num) (hG.up (hG.w397981 g) (by norm_num : 2 ≤ 3))
    exact hG.v707039 (i := 3) h1 h2
  have w462571 : A ^ (A + A + 15) ≤ g₂ := hG.v049081 (i := 4) w848249 w354342
  have w754623 : A ≤ g₂ := hG.w324033 (by norm_num) le_rfl
  have w401259 : ∀ i b l, w913095 (c' i b l) ≤ g₂ := fun i b l => by
    refine (w450624 i b l).trans ?_
    have w367731 : ((S.r + 2 : ℕ) : ℝ) ≤ A := by exact_mod_cast (by omega : S.r + 2 ≤ A)
    have w688451 : ((G g + 2 : ℕ) : ℝ) ^ (S.r + 1) ≤ (A : ℝ) ^ A :=
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast w091380) _).trans
        (pow_le_pow_right₀ (by linarith) (by omega))
    have hf : (A : ℝ) ^ (A + 13) + finrank ℚ S.k ≤ (A : ℝ) ^ (A + 14) := by
      have : (finrank ℚ S.k : ℝ) ≤ (A : ℝ) ^ (A + 13) :=
        (by exact_mod_cast (by omega : finrank ℚ S.k ≤ A) : (finrank ℚ S.k : ℝ) ≤ A).trans
          (le_self_pow₀ (by linarith) (by omega))
      calc _ ≤ 2 * (A : ℝ) ^ (A + 13) := by linarith
        _ ≤ (A : ℝ) * (A : ℝ) ^ (A + 13) := mul_le_mul_of_nonneg_right hA2 (by positivity)
        _ = _ := by ring
    calc ((S.r : ℝ) + 2) * ((G g : ℝ) + 2) ^ (S.r + 1) * ((A : ℝ) ^ (A + 13) + finrank ℚ S.k)
        ≤ (A : ℝ) * (A : ℝ) ^ A * (A : ℝ) ^ (A + 14) := by
          push_cast at w367731 w688451
          gcongr
      _ = (A : ℝ) ^ (A + A + 15) := by ring
      _ ≤ g₂ := by exact_mod_cast w462571
  have w497355 : ∀ i b l, (c' i b l).totalDegree ≤ g₂ := fun i b l =>
    (w363983 i b l).totalDegree_le.trans (by omega)
  obtain ⟨N, w595136, hN⟩ := w277716 g₂ S.k θ S.r hθ (by
    obtain ⟨H, w152520, w954584, w528251⟩ := hex
    exact ⟨H, w152520, w903625.w586498 (by omega) w954584, w528251⟩) (by omega)
  have w812651 : (N : S.k) ≠ 0 := Nat.cast_ne_zero.2 w595136
  obtain ⟨κ, μ, w274686⟩ := w199175 w361493 hT S hΛ hζ w784983 w799057 w613851
  let c'' : Fin (S.r + 1) → Fin (S.r + 1) → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k :=
    fun i b l => C (N : S.k) * c' i b l
  have w107972 : ∀ (L : Type) [Field L] [Algebra S.k L] (x y : Fin (S.r + 1) → L) i b, x b ≠ 0 →
      w398704 (G g + 1) (c'' i b) ∅ b x y = algebraMap S.k L N *
        ∑ l, aeval (fun j => x j / x b) (c i b l) * ((y l * x b - x l * y b) / x b ^ 2) := by
    intro L _ _ x y i b hb
    rw [← w275438 L x y i b hb]
    simp only [w398704, c'', map_mul, aeval_C, Finset.notMem_empty, if_false, mul_one]
    rw [← mul_div_assoc, Finset.mul_sum]
    simp only [mul_assoc]
  have hν : ∀ (L : Type) [Field L] [Algebra S.k L] (x y : Fin (S.r + 1) → L) b, v732650 ρ₁ x y → x b ≠ 0 → ∀ i,
      w398704 (G g + 1) (c'' i b) ∅ b x y =
        ∑ a, algebraMap S.k L (N * κ i a) * w398704 S.ω.M (S.ω.c a b) ∅ b x y := by
    intro L _ _ x y b h hb i
    have hS := w943851 S w799057 h
    have w062432 : ∀ a, w398704 S.ω.M (S.ω.c a b) ∅ b x x = 0 := fun a => by
      have := S.ω.w049674 L x (fun i => (hS.2 i).1) (hint x hS.1) a b hb
      rwa [hΛ b] at this
    obtain ⟨h1, -⟩ := w274686 L _ _ b (w219562 w784983 h hb) (div_self hb) (by ring)
    rw [w107972 L x y i b hb, h1 i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [w472723 (S.ω.homogeneous a b) b hb (w062432 a) y, map_mul, map_natCast]
    ring
  have hω : ∀ (L : Type) [Field L] [Algebra S.k L] (x y : Fin (S.r + 1) → L) b, v732650 ρ₁ x y → x b ≠ 0 → ∀ a,
      w398704 S.ω.M (S.ω.c a b) ∅ b x y =
        ∑ i, algebraMap S.k L (μ a i / N) * w398704 (G g + 1) (c'' i b) ∅ b x y := by
    intro L _ _ x y b h hb a
    have hS := w943851 S w799057 h
    have w062432 : w398704 S.ω.M (S.ω.c a b) ∅ b x x = 0 := by
      have := S.ω.w049674 L x (fun i => (hS.2 i).1) (hint x hS.1) a b hb
      rwa [hΛ b] at this
    obtain ⟨-, h2⟩ := w274686 L _ _ b (w219562 w784983 h hb) (div_self hb) (by ring)
    rw [w472723 (S.ω.homogeneous a b) b hb w062432 y, h2 a]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [w107972 L x y i b hb, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ w812651]
  let ω₁ : w473788 ρ₁ :=
    { M := G g + 1
      g := S.r + 1
      c := c''
      Λ := fun _ => ∅
      homogeneous := fun a b l => (w363983 a b l).C_mul _
      unit := fun _ _ _ _ _ _ _ _ l hl => absurd hl (Finset.notMem_empty l)
      w049674 := fun L _ _ x _ _ a b hb => by
        show w398704 (G g + 1) (c'' a b) ∅ b x x = 0
        rw [w107972 L x x a b hb]
        simp
      glue := fun L _ _ x y h _ a b b' hb hb' => by
        show w398704 (G g + 1) (c'' a b) ∅ b x y = w398704 (G g + 1) (c'' a b') ∅ b' x y
        rw [hν L x y b h hb a, hν L x y b' h hb' a]
        refine Finset.sum_congr rfl fun a' _ => ?_
        have hS := w943851 S w799057 h
        have := S.ω.glue L x y hS (hint x hS.1) a' b b' hb hb'
        rw [hΛ b, hΛ b'] at this
        rw [this] }
  have w003287 : ∀ {L : Type} [Field L] [Algebra S.k L] {o' : Fin (S.r + 1)} {x : Fin (S.r + 1) → L},
      ω₁.w402805 o' x → S.ω.w402805 o' x ∧ x ≠ 0 := fun {L} _ _ {o'} {x} hx => by
    have hx0 : x ≠ 0 := fun h0 => by simpa [h0] using hx.2.1
    exact ⟨⟨hΛ o', hx.2.1, (w030709 S hΛ w784983 w799057 hx0).2 hx.2.2⟩, hx0⟩
  have w012739 : ∀ (L : Type) [Field L] [Algebra S.k L] (o' : Fin (S.r + 1)) (x : Fin (S.r + 1) → L),
      ω₁.w402805 o' x → ∀ D : Derivation S.k L L,
      (∀ i, ω₁.v080867 i o' x D = ∑ a, algebraMap S.k L (N * κ i a) * S.ω.v080867 a o' x D) ∧
      ∀ a, S.ω.v080867 a o' x D = ∑ i, algebraMap S.k L (μ a i / N) * ω₁.v080867 i o' x D := by
    intro L _ _ o' x hx D
    obtain ⟨hxS, hx0⟩ := w003287 hx
    have ht := w969213 hx0 hx.2.2 D
    have hb : x o' ≠ 0 := by rw [hx.2.1]; exact one_ne_zero
    refine ⟨fun i => ?_, fun a => ?_⟩
    · rw [w396686 ω₁ hx, hν L x _ o' ht hb i]
      simp only [w396686 S.ω hxS]
    · rw [w396686 S.ω hxS, hω L x _ o' ht hb a]
      exact Finset.sum_congr rfl fun i _ =>
        congrArg (fun t => algebraMap S.k L (μ a i / N) * t) (w396686 ω₁ hx i D).symm
  have w477261 : ω₁.v862333 := fun L _ _ o' x hx D hD l =>
    S.spanning L o' x (w003287 hx).1 D (fun a => by rw [(w012739 L o' x hx D).2 a]; simp [hD]) l
  have hclosed : ω₁.v556251 := fun L _ _ o' x hx i D D' => by
    have w239453 : ∀ (E : Derivation S.k L L) (u : S.k) (t : L), E (algebraMap S.k L u * t) = algebraMap S.k L u * E t :=
      fun E u t => by rw [← Algebra.smul_def, E.map_smul, Algebra.smul_def]
    rw [(w012739 L o' x hx D').1 i, (w012739 L o' x hx D).1 i, (w012739 L o' x hx ⁅D, D'⁆).1 i, map_sum, map_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [w239453, w239453, ← mul_sub, S.closed L o' x (w003287 hx).1 a D D']
  obtain ⟨G₁, e, w553670, he⟩ := w398425 S hΛ w784983 w799057 law w451795 ω₁ (fun _ => rfl) (fun a a' => N * κ a a')
    (fun L _ _ o' x hx a D => (w012739 L o' x hx D).1 a)
  have hgen : ω₁.v079265 o ζ := by
    obtain ⟨⟨-, w301403, w939983⟩, hadj, w217862⟩ := hζ
    have w396909 : ζ ≠ 0 := fun h0 => by simp [h0] at w301403
    refine ⟨⟨rfl, w301403, (w030709 S hΛ w784983 w799057 w396909).1 w939983⟩, hadj, fun L _ _ P q m' hq w190203 => ?_⟩
    exact w217862 L ⟨P.1, (w030709 S hΛ w784983 w799057 P.1.rep_nonzero).2 P.2.1, hint _ P.1.rep_nonzero⟩ q m' hq w190203
  have w839725 : ∀ {x : ℕ}, x ≤ A → x ≤ G' g := fun hx => w922230.le (i := 2) hx (by norm_num)
  refine ⟨ω₁, G₁, e, w477261, hclosed, fun _ => rfl, ⟨hθ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hgen, he⟩
  · obtain ⟨H, w152520, w954584, w528251⟩ := hex
    exact ⟨H, w152520, w903625.w586498 (w839725 (by omega)) w954584, w528251⟩
  · simpa using w839725 (by omega)
  · exact w839725 (by omega)
  · exact w839725 (x := G g + 1) (by omega)
  · exact w839725 (x := S.r + 1) (by omega)
  · intro i
    obtain ⟨q, hq, he⟩ := w691115 i
    exact ⟨q, w903625.w586498 (w839725 (by omega)) hq, he⟩
  · intro a b l
    obtain ⟨q, hq, he⟩ := hN (c' a b l) (w497355 a b l) (w401259 a b l)
    exact ⟨q, w903625.w586498 (w922230.le (i := 6) le_rfl (by norm_num)) hq, he⟩
  · exact w553670 (fun P => ∃ q, v992012 g q ∧ aeval (fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (C θ) X) q = P) hls

end w387988.w430892
