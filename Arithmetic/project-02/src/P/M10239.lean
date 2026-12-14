import P.M22377

open scoped BigOperators
noncomputable section
namespace w439130.Flat.v033979.w197696
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w906888 w189600
open w357961.w080701 (w702044)

variable {p : ℕ} [Fact p.Prime] {r : ℕ} (f : v943885 r) {𝒲 : Type} {o : 𝒲 → Fin 6 → ℝ} {G : 𝒲 → ℝ}

private theorem w154270 (x y : MvPolynomial (w667447 r) ℤ) : symbol p 2 (x * y) = symbol p 2 x * symbol p 2 y :=
  eval₂_mul _ _

private theorem w408980 (x : MvPolynomial (w667447 r) ℤ) (k : ℕ) : symbol p 2 (x ^ k) = symbol p 2 x ^ k :=
  eval₂_pow _ _

private theorem w649440 (x y : MvPolynomial (w667447 r) ℤ) : symbol p 2 (x - y) = symbol p 2 x - symbol p 2 y :=
  eval₂_sub _ _ _

private theorem w746659 : (symbol p 2 f.v206528).coeff 0 ∈ w271546 p _ (w702044 p) 1 (1 / p) ∧
    (symbol p 2 f.snd).coeff 0 ∈ w271546 p _ (w702044 p) 1 (1 / p) ∧ (symbol p 2 f.snd).coeff 1 ∈ w271546 p _ (w702044 p) 1 1 := by
  have ha := w480607 (p := p) 1 (Sum.inl 0 : w667447 r)
  have hb := w480607 (p := p) 1 (Sum.inl 1 : w667447 r)
  have hab : (symbol p 2 (X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (w667447 r) ℤ)).coeff 0 ∈
      w271546 p _ (w702044 p) 1 (1 / p) := by
    rw [show symbol p 2 (X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (w667447 r) ℤ) =
      symbol p 2 (X (Sum.inl 0)) + symbol p 2 (X (Sum.inl 1)) from eval₂_add _ _, WittVector.add_coeff_zero]
    exact add_mem ha.1 hb.1
  unfold v943885.v206528 v943885.snd
  generalize f.v761929 = i
  fin_cases i
  exacts [⟨ha.1, hb⟩, ⟨hb.1, ha⟩, ⟨hab, ha⟩]

private theorem w849280 : f.e * f.v668546 2 = f.k * f.v668546 0 + f.e * f.v668546 1 ∧ f.v668546 3 = 7 ∧ f.v668546 4 = 7 ∧
    f.e ≠ 0 ∧ f.k + 3 * f.e + 3 ≤ w807820 r := by
  have h : w807820 r = 8 * r ^ 3 + 24 * r ^ 2 + 24 * r + 8 := by unfold w807820; ring
  rcases f with x | j
  · have h₁ := x.2.2.1.2
    have h₂ := x.2.2.2.2
    refine ⟨?_, rfl, rfl, Nat.succ_ne_zero _, ?_⟩
    · show v943885.e (.inl x) * (21 * v943885.k (.inl x) + 20) =
        v943885.k (.inl x) * (7 * v943885.e (.inl x)) + v943885.e (.inl x) * (14 * v943885.k (.inl x) + 20)
      ring
    · show (x.2.2.2 : ℕ) + 3 * ((x.2.2.1 : ℕ) + 1) + 3 ≤ _
      omega
  · refine ⟨?_, rfl, rfl, one_ne_zero, ?_⟩
    · show 1 * (r + 2) = r * 1 + 1 * 2
      ring
    · show r + 3 * 1 + 3 ≤ _
      omega

private theorem w738041 (hs : w672365) (hp : p ≠ 2) (hg : ∀ v, f.w827823 (o v) (G v)) :
    ∃ (u : ℕ) (Z : w090445 p 2 (w667447 r)), f.w393435 2 = u + 1 ∧
      f.w014387 = 2 * u + f.e * f.v668546 2 + (f.e - 1) * (u + 1) ∧
      ((symbol p 2 f.v791575).coeff 0 ∈ w662246 p (v668546 r) f.v489398 f.w393435 o 1 u fun _ => 0) ∧
      (symbol p 2 f.v791575).coeff 0 ∈ w271546 p _ (w702044 p) 1 (1 / p) ∧ (symbol p 2 f.v791575).coeff 1 ∈ w271546 p _ (w702044 p) 1 1 ∧
      Z ∈ w530897 p (v668546 r) f.v489398 f.w393435 o 4 (2 * u + 2) G ∧
      ((symbol p 2 f.v791575).coeff 0 ^ p) ^ 2 * w616948 (symbol p 2 f.v206528) (symbol p 2 f.snd) =
        w616948 (symbol p 2 f.top) (symbol p 2 f.v791575 * symbol p 2 f.snd) + Z := by
  cases hf : f.shift
  · have hu : symbol p 2 f.v791575 = 1 := by
      rw [v943885.v791575, hf, if_neg Bool.false_ne_true]
      exact eval₂_one _ _
    refine ⟨0, 0, by simp [v943885.w393435, hf], by simp [v943885.w014387, v943885.w393435, hf], ?_, ?_, ?_,
      zero_mem _, ?_⟩ <;> rw [hu]
    · rw [WittVector.one_coeff_zero]
      exact w636606 (w173276 le_rfl (w504994 _) (w504994 _)) (by positivity) (by simp) (by simp)
    · rw [WittVector.one_coeff_zero]
      exact w497118 (by positivity) (w504994 _)
    · rw [WittVector.one_coeff_eq_of_pos _ _ _ one_pos]
      exact zero_mem _
    · rw [WittVector.one_coeff_zero, v943885.top, hf, if_neg Bool.false_ne_true, one_pow, one_pow, one_mul, one_mul,
        add_zero]
  · obtain ⟨-, w₃, w₄, -⟩ := w849280 f
    have hu : f.v791575 = f.w185648 3 := by rw [v943885.v791575, hf, if_pos rfl]
    have ht : f.top = f.w185648 3 * f.v206528 - f.w185648 4 * f.snd := by rw [v943885.top, hf, if_pos rfl]
    have hε := w753118 (p := p) (w := v668546 r) (g := f.v489398) (m := f.w393435) (o := o) (.inr (f, 3))
    have hA := w753118 (p := p) (w := v668546 r) (g := f.v489398) (m := f.w393435) (o := o) (.inr (f, 4))
    have hd := w480607 (p := p) 1 (.inr (f, 3) : w667447 r)
    rw [show v668546 r (.inr (f, 3)) = 7 from w₃] at hε
    rw [show v668546 r (.inr (f, 4)) = 7 from w₄] at hA
    have hl : (symbol p 2 f.v206528).coeff 0 ∈ w662246 p (v668546 r) f.v489398 f.w393435 o 1 (1 : ℕ) fun v => o v 1 :=
      w861683 (w001952 (g := f.v489398) 0) le_rfl le_rfl fun v => (hg v).least.1
    have hl' : (symbol p 2 f.snd).coeff 0 ∈ w662246 p (v668546 r) f.v489398 f.w393435 o 1 (1 : ℕ) fun v => o v 1 :=
      w001952 (g := f.v489398) 1
    have z₁ := w957080 (w730338 (w479518 hl') 2) (sub_mem (w957080 (w479518 hA.1) hε.2) (w957080 (w479518 hε.1) hA.2))
    have z₂ := w957080 (w479518 (v319878 hε.1 hl'))
      (w708170 (w951917 (hs p hp).1 (v319878 hε.1 hl) (neg_mem (v319878 hA.1 hl'))))
    rw [hu, ht]
    refine ⟨7, _, by simp [v943885.w393435, hf], by simp [v943885.w014387, v943885.w393435, hf], hε.1, hd.1, hd.2,
      add_mem (w636606 z₁ (by norm_num) (by norm_num) fun v => ?_) (w636606 z₂ (by norm_num) (by norm_num) fun v => ?_),
      ?_⟩
    · have := (hg v).w464261.2.2.2 hf
      push_cast
      linarith
    · linarith [(hg v).w464261.2.2.2 hf]
    · simp only [v943885.w185648, w649440, w154270, w616948, w295543 hs hp, v560718 hs hp, w420207,
        w417801, sub_pow_char, mul_pow]
      ring

private theorem w579284 (hs : w672365) (hp : p ≠ 2) {n L Y E M : WittVector p (w090445 p 2 (w667447 r))} (e k : ℕ)
    {a b c d : ℝ} (hn : n.coeff 0 ∈ w662246 p (v668546 r) f.v489398 f.w393435 o 1 a fun v => o v 5)
    (hn₁ : n.coeff 1 ∈ w530897 p (v668546 r) f.v489398 f.w393435 o 1 a fun _ => 0)
    (hY : Y.coeff 0 ∈ w662246 p (v668546 r) f.v489398 f.w393435 o 1 b fun v => o v 3)
    (w019538 : Y.coeff 1 ∈ w530897 p (v668546 r) f.v489398 f.w393435 o 1 b fun _ => 0)
    (hE : E.coeff 0 ∈ w662246 p (v668546 r) f.v489398 f.w393435 o 1 c fun v => o v 4)
    (w371426 : E.coeff 1 ∈ w530897 p (v668546 r) f.v489398 f.w393435 o 1 c fun _ => 0)
    (hL : L.coeff 0 ∈ w662246 p (v668546 r) f.v489398 f.w393435 o 1 d fun v => o v 2)
    (hM : M.coeff 0 ∈ w662246 p (v668546 r) f.v489398 f.w393435 o 2 d fun v => o v 1)
    (hom : ((e : ℝ) + 1) * a = k * b + (e + 1) * c)
    (rel : ∀ v, ((e : ℝ) + 1) * (o v 5 + o v 2) = k * o v 3 + (e + 1) * (o v 4 + o v 1)) (hg : ∀ v, f.w827823 (o v) (G v)) :
    M.coeff 0 ^ p * (L.coeff 0 ^ p) ^ (e + 1) * (n ^ (e + 1)).coeff 1 -
        (M.coeff 0 ^ p) ^ (e + 2) * (Y ^ k * E ^ (e + 1)).coeff 1 +
        M.coeff 0 ^ p * aeval ![(n ^ (e + 1)).coeff 0 * L.coeff 0 ^ (e + 1),
          -((Y ^ k * E ^ (e + 1)).coeff 0 * M.coeff 0 ^ (e + 1))] (v978183 p) ∈
      w530897 p (v668546 r) f.v489398 f.w393435 o (k + 3 * (e + 1) + 2) ((e + 1) * a + (e + 2) * d)
        fun v => (e + 1) * o v 5 + e * o v 2 + G v := by
  have e₀ : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have k₀ : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  rw [v560718 hs hp, mul_add ((M.coeff 0 ^ p) ^ (e + 2)), w420207, w332148, w332148,
    w332148]
  refine add_mem (sub_mem ?_ (add_mem ?_ ?_)) ?_
  · refine w636606 (w957080 (w957080 (w479518 hM) (w730338 (w479518 hL) (e + 1)))
      (w416835 hs hp hn hn₁ (e + 1))) ?_ ?_ fun v => ?_ <;> push_cast
    exacts [by linarith, by linarith, by linarith [(hg v).w464261.2.2.1]]
  · refine w636606 (w957080 (w730338 (w479518 hM) (e + 2)) (w957080 (w479518 (w078246 hY k))
      (w416835 hs hp hE w371426 (e + 1)))) ?_ ?_ fun v => ?_ <;> push_cast
    exacts [by linarith, by linarith, by linarith [(hg v).w464261.2.1, rel v]]
  · refine w636606 (w957080 (w730338 (w479518 hM) (e + 2)) (w957080 (w479518 (w078246 hE (e + 1)))
      (w416835 hs hp hY w019538 k))) ?_ ?_ fun v => ?_ <;> push_cast
    exacts [by linarith, by linarith, by linarith [(hg v).w464261.1, rel v]]
  · refine w636606 (w957080 (w479518 hM) (w708170 (w951917 (hs p hp).1
      (w861683 (v319878 (w078246 hn (e + 1)) (w078246 hL (e + 1))) ?_ ?_ fun v => ?_)
      (neg_mem (v319878 (v319878 (w078246 hY k) (w078246 hE (e + 1))) (w078246 hM (e + 1))))))) ?_ ?_ fun v => ?_ <;>
      push_cast
    exacts [by linarith, by linarith, by linarith [rel v], by linarith, by linarith,
      by linarith [(hg v).w464261.1, (hg v).nonneg 3, rel v]]

private theorem w684248 (hg : ∀ v, f.w827823 (o v) (G v)) {B : MvPolynomial (Fin 2) (w702044 p)} {δ : ℕ}
    (hB : B.IsHomogeneous δ) (δ₁ : p ≤ 2 * δ + 1) (δ₂ : 2 * δ ≤ p + 1) :
    aeval ![(symbol p 2 f.v206528).coeff 0, (symbol p 2 f.snd).coeff 0] B ∈ w271546 p _ (w702044 p) 1 1 ∧
    ∀ x ∈ w530897 p (v668546 r) f.v489398 f.w393435 o (w807820 r - 1) (f.w014387 + 2)
      fun v => f.w750065 (o v) + G v, aeval ![(symbol p 2 f.v206528).coeff 0, (symbol p 2 f.snd).coeff 0] B * x ∈
        w280380 p (v668546 r) f.v489398 f.w393435 o (w807820 r) (f.w014387 + 5 / 2 + 1 / (2 * p))
          fun v => f.w750065 (o v) + G v + (1 / 2 - 1 / (2 * p)) * o v 1 := by
  have p₂ := (Fact.out : p.Prime).two_le
  have p₀ : (0 : ℝ) < p := Nat.cast_pos.2 (by omega)
  have pp : (p : ℝ) * (1 / p) = 1 := mul_one_div_cancel p₀.ne'
  have a₀ : (0 : ℝ) ≤ 1 / p := by positivity
  have a₁ := mul_le_mul_of_nonneg_right (show (p : ℝ) ≤ 2 * δ + 1 by exact_mod_cast δ₁) a₀
  have a₂ := mul_le_mul_of_nonneg_right (show 2 * (δ : ℝ) ≤ p + 1 by exact_mod_cast δ₂) a₀
  have a₃ := mul_le_mul_of_nonneg_right (show (δ : ℝ) ≤ p by exact_mod_cast (by omega : δ ≤ p)) a₀
  obtain ⟨dl, w525242, -⟩ := w746659 (p := p) f
  have hl : (symbol p 2 f.v206528).coeff 0 ∈ w662246 p (v668546 r) f.v489398 f.w393435 o 1 (1 : ℕ) fun v => o v 1 :=
    w861683 (w001952 (g := f.v489398) 0) le_rfl le_rfl fun v => (hg v).least.1
  have hl' : (symbol p 2 f.snd).coeff 0 ∈ w662246 p (v668546 r) f.v489398 f.w393435 o 1 (1 : ℕ) fun v => o v 1 :=
    w001952 (g := f.v489398) 1
  rw [show 1 / (2 * (p : ℝ)) = 1 / p / 2 by field_simp]
  refine ⟨w497118 (by linarith) (w145449 _ _ δ (w951917 hB dl w525242)), fun x hx => w371716 _
    (w636606 (w957080 (w933705 δ (w951917 hB hl hl')) hx) (by linarith) ?_ fun v => ?_)⟩
  · rw [Nat.cast_one]
    linarith
  · rw [div_eq_mul_one_div (o v 1)]
    linarith [mul_le_mul_of_nonneg_right (show 1 / 2 - 1 / (p : ℝ) / 2 ≤ δ * (1 / p) by linarith) ((hg v).nonneg 1)]

private theorem w419356 {e : ℕ} (he : f.e = e + 1) :
    symbol p 2 f.v748800 = symbol p 2 (f.w185648 2) ^ (e + 1) * symbol p 2 f.top ^ (e + 1) -
      symbol p 2 (f.w185648 0) ^ f.k * symbol p 2 (f.w185648 1) ^ (e + 1) * (symbol p 2 f.v791575 * symbol p 2 f.snd) ^ (e + 1) ∧
    w899055 p 2 f.lead = ((symbol p 2 f.v791575).coeff 0 ^ p) ^ 2 *
      ((symbol p 2 (f.w185648 2) ^ (e + 1)).coeff 0 ^ p * ((symbol p 2 f.top).coeff 0 ^ p) ^ e) := by
  constructor
  · rw [v943885.v748800, he]
    simp only [w649440, w154270, w408980]
    ring
  · rw [w304447, v943885.lead, he, Nat.add_sub_cancel]
    simp only [w154270, w408980, w420207, w332148]
    ring

private theorem v279246 {S : Type} [CommRing S] {c U n L W W' Z ρ₀ ρ₁ m₀ m₁ t₁ t₂ t₃ : S} (B A l l' : S)
    (key : c * n * L * W' = c * ρ₀ * m₁ - m₀ * ρ₁ + t₁ - t₂ + t₃) (shift : U ^ 2 * W = W' + Z) :
    c * (U ^ 2 * (n * L) * (B * W + l * l' * A)) = c * (B * (n * L * Z) + A * (U ^ 2 * (n * L) * (l * l'))) +
      B * (t₁ - t₂ + t₃) + (c * (ρ₀ * (B * m₁)) - ρ₁ * (B * m₀)) := by
  linear_combination B * key + c * B * n * L * shift

theorem w851822 (hs : w672365) (hp : p ≠ 2) (he : f.e < p) {B A : MvPolynomial (Fin 2) (w702044 p)}
    (hh : w628215 B A) (hg : ∀ v, f.w827823 (o v) (G v)) :
    w899055 p 2 f.lead * v449027 B A (symbol p 2 f.v206528) (symbol p 2 f.snd) ∈
    w280380 p (v668546 r) f.v489398 f.w393435 o (w807820 r) (f.w014387 + 5 / 2 + 1 / (2 * p))
      (fun v => f.w750065 (o v) + G v + (1 / 2 - 1 / (2 * p)) * o v 1) ⊔
      w712334 p 2 (w807820 r) v943885.v748800 := by
  obtain ⟨δ, hB, hA, δ₁, δ₂⟩ := hh
  obtain ⟨w187344, w883154⟩ := w684248 f hg hB δ₁ δ₂
  obtain ⟨-, w732848⟩ := w684248 f hg hA δ₁ δ₂
  obtain ⟨u, Z, w320258, w888443, hU, w634155, w235681, w512847, hW⟩ := w738041 f hs hp hg
  obtain ⟨hom, -, -, e₀, step⟩ := w849280 f
  obtain ⟨-, w651321, dl₁⟩ := w746659 (p := p) f
  obtain ⟨e, hfe⟩ := Nat.exists_eq_add_one_of_ne_zero e₀
  obtain ⟨hρ, hlead⟩ := w419356 (p := p) f hfe
  have pp : (p : ℝ) * (1 / p) = 1 := mul_one_div_cancel (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hl : (symbol p 2 f.v206528).coeff 0 ∈ w662246 p (v668546 r) f.v489398 f.w393435 o 1 (1 : ℕ) fun v => o v 0 :=
    w001952 (g := f.v489398) 0
  have hl' : (symbol p 2 f.snd).coeff 0 ∈ w662246 p (v668546 r) f.v489398 f.w393435 o 1 (1 : ℕ) fun v => o v 1 :=
    w001952 (g := f.v489398) 1
  have hL : (symbol p 2 f.top).coeff 0 ∈ w662246 p (v668546 r) f.v489398 f.w393435 o 1 (u + 1) fun v => o v 2 :=
    w861683 (w001952 (g := f.v489398) 2) le_rfl (by rw [w320258, Nat.cast_succ]) fun _ => le_rfl
  have hn : (symbol p 2 (f.w185648 2)).coeff 0 ∈ w662246 p (v668546 r) f.v489398 f.w393435 o 1 (f.v668546 2) fun v => o v 5 :=
    w001952 (g := f.v489398) 5
  have hM : (symbol p 2 f.v791575 * symbol p 2 f.snd).coeff 0 ∈
      w662246 p (v668546 r) f.v489398 f.w393435 o 2 (u + 1) fun v => o v 1 := by
    rw [w420207]
    exact w861683 (v319878 hU hl') (by norm_num) (by norm_num) fun _ => (zero_add _).ge
  have hN := w957080 (w479518 (w078246 hn (e + 1))) (w730338 (w479518 hL) e)
  rw [← w332148 (symbol p 2 (f.w185648 2))] at hN
  have e₁ : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have k₁ : (0 : ℝ) ≤ f.k := Nat.cast_nonneg _
  rw [hfe] at hom step w888443 he
  have w979995 : (f.k : ℝ) + 3 * (e + 1) + 3 ≤ w807820 r := by exact_mod_cast step
  have w768322 : (f.w014387 : ℝ) = 2 * u + (e + 1) * f.v668546 2 + e * (u + 1) := by exact_mod_cast w888443
  have order : ∀ v, f.w750065 (o v) = (e + 1) * o v 5 + e * o v 2 := fun v => by
    rw [v943885.w750065, hfe, Nat.cast_succ, add_sub_cancel_right]
  have w787435 : ∀ v, G v ≤ o v 0 + o v 1 := fun v => by
    cases hf : f.shift
    · linarith only [(hg v).least.2.2 hf, (hg v).w464261.1, (hg v).nonneg 3]
    · linarith only [(hg v).least.1, (hg v).w464261.2.2.2 hf]
  have t₀ := w883154 _ (w636606 (w957080 hN w512847) (by push_cast; linarith only [w979995, e₁, k₁])
    (by push_cast; linarith only [w768322]) fun v => by push_cast; linarith only [order v])
  have hY : (symbol p 2 (f.w185648 0)).coeff 0 ∈ w662246 p (v668546 r) f.v489398 f.w393435 o 1 (f.v668546 0) fun v => o v 3 :=
    w001952 (g := f.v489398) 3
  have hE : (symbol p 2 (f.w185648 1)).coeff 0 ∈ w662246 p (v668546 r) f.v489398 f.w393435 o 1 (f.v668546 1) fun v => o v 4 :=
    w001952 (g := f.v489398) 4
  have second : ∀ i, (symbol p 2 (f.w185648 i)).coeff 1 ∈
      w530897 p (v668546 r) f.v489398 f.w393435 o 1 (f.v668546 i) fun _ => 0 := fun i =>
    (w753118 (p := p) (w := v668546 r) (g := f.v489398) (m := f.w393435) (o := o) (.inr (f, i))).2
  have hom' : ((e : ℝ) + 1) * f.v668546 2 = f.k * f.v668546 0 + (e + 1) * f.v668546 1 := by exact_mod_cast hom
  have rel : ∀ v, ((e : ℝ) + 1) * (o v 5 + o v 2) = f.k * o v 3 + (e + 1) * (o v 4 + o v 1) := fun v => by
    have := (hg v).rel
    rwa [hfe, Nat.cast_succ] at this
  have t₁ := w883154 _ (w636606 (w579284 f hs hp e f.k hn (second 2) hY (second 0) hE (second 1) hL hM hom' rel hg)
    (by linarith only [w979995]) (by linarith only [w768322]) fun v => by linarith only [order v])
  have t₂ := w732848 _ (w636606 (w957080 (w957080 (w730338 (w479518 hU) 2) hN) (w957080 (w479518 hl) (w479518 hl')))
    (by push_cast; linarith only [w979995, e₁, k₁]) (by push_cast; linarith only [w768322])
    fun v => by push_cast; linarith only [order v, w787435 v])
  have s₀ := w373742 (p := p) (k := w807820 r) (by omega) v943885.v748800 f
    (w497118 (by rw [pp]; linarith only [w979995, e₁, k₁]) (w294710 w187344
      (add_mem (w294710 (w539713 w634155 p) dl₁) (w294710 (w539713 w651321 p) w235681))))
  have s₁ := w019354 (p := p) (k := w807820 r) (by omega) v943885.v748800 f
    (w497118 (by rw [mul_add, pp]; linarith only [w979995, e₁, k₁]) (w294710 w187344 (w539713 (w294710 w634155 w651321) p)))
  rw [← v560718 hs hp] at s₀
  rw [← w420207] at s₁
  have key := w628129 hs hp (symbol p 2 (f.w185648 2) ^ (e + 1))
    (symbol p 2 (f.w185648 0) ^ f.k * symbol p 2 (f.w185648 1) ^ (e + 1)) (symbol p 2 f.top)
    (symbol p 2 f.v791575 * symbol p 2 f.snd) e
  have unit : ((e + 1 : ℕ) : w702044 p) ≠ 0 := fun h =>
    absurd (Nat.le_of_dvd e.succ_pos ((CharP.cast_eq_zero_iff (w702044 p) p _).1 h)) he.not_ge
  have sum := Submodule.add_mem_sup (add_mem (nsmul_mem (add_mem t₀ t₂) (e + 1)) t₁) (sub_mem (nsmul_mem s₀ (e + 1)) s₁)
  rw [nsmul_eq_mul, nsmul_eq_mul] at sum
  rw [← hρ] at key
  rw [← Submodule.smul_mem_iff _ unit, Algebra.smul_def, map_natCast, hlead, v449027, v279246 _ _ _ _ key hW]
  exact sum

end w439130.Flat.v033979.w197696
