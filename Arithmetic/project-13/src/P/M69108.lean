import P.M89658
import P.M40766
import P.M78089
import P.M19127
import P.M69696
import P.M88122
import P.M00188
import P.M07387
import P.M65838
import P.M99878
import P.M59505
import P.M10674
import P.M82282
import P.M09622
import P.M77512
import P.M60024

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E (v936915 w931289)

namespace w895936

structure w456370 (A : v166225) (n : ℕ) where
  V : Type
  R : Type
  w091526 : Fintype V
  w121722 : DecidableEq V
  w020107 : Fintype R
  w821140 : DecidableEq R
  Z : V → v936915
  z : V → ℝ
  w : R → V → A.v129527
  a : R × Fin n → ℝ≥0
  y : A.M.F
  e : ℝ
  c : ℕ

attribute [local instance] w456370.w091526 w456370.w121722 w456370.w020107 w456370.w821140

variable {A : v166225} {n : ℕ}

def w042321 (K : v479324 A n) (s : w456370 A n) (p : w354531 × (s.V → v936915)) : Prop :=
  w931289 (Sum.elim s.Z p.2) (Sum.elim s.z s.z) 0 ∧
    K.w765278 (Sum.elim s.Z p.2) (w286084 s.w s.w) (w272303 s.a s.a) (s.y ⊞₂ p.1 • s.y)
      (2 * s.e + 1) 100 (2 * s.c + 1) ∧
    w113447 K.S (w272303 s.a s.a) 0 = √2 * w113447 K.S s.a 0

open Classical in
def v918387 (K : v479324 A n) (s : w456370 A n) : w354531 × (s.V → v936915) :=
  if h : ∃ p, w042321 K s p then h.choose else (1, s.Z)

theorem w782444 {K : v479324 A n} {s : w456370 A n} (h : ∃ p, w042321 K s p) :
    w042321 K s (v918387 K s) := by
  unfold v918387
  split
  · next h' => exact h'.choose_spec
  · contradiction

def next (K : v479324 A n) (s : w456370 A n) : w456370 A n where
  V := s.V ⊕ s.V
  R := s.R ⊕ s.R
  w091526 := inferInstance
  w121722 := inferInstance
  w020107 := inferInstance
  w821140 := inferInstance
  Z := Sum.elim s.Z (v918387 K s).2
  z := Sum.elim s.z s.z
  w := w286084 s.w s.w
  a := w272303 s.a s.a
  y := s.y ⊞₂ (v918387 K s).1 • s.y
  e := 2 * s.e + 1
  c := 2 * s.c + 1

def w767405 (K : v479324 A n) (s₀ : w456370 A n) : ℕ → w456370 A n
  | 0 => s₀
  | l + 1 => next K (w767405 K s₀ l)

structure w620518 (K : v479324 A n) (N : ℕ) (g : ℝ) (l : ℕ) (s : w456370 A n) : Prop where
  w024166 : w931289 s.Z s.z 0
  size : ∀ α, K.w922789 ≤ s.z α
  card : Fintype.card s.V ≤ 2 ^ l * N
  rep : K.w765278 s.Z s.w s.a s.y s.e 100 s.c
  err : s.e + 1 = 2 ^ l * (K.w485201 60 + 1)
  w361913 : s.c + 1 = 2 ^ (l + 1)
  gram : w113447 K.S s.a 0 = √2 ^ l * g

theorem w089393 {K : v479324 A n} (hK : K.w306008) {l : ℕ} (hl : l ≤ K.j₀) :
    2 ^ (l + 1) ≤ 4 * K.Q ^ 42 := by
  have h₁ : 2 ^ l ≤ 2 ^ K.j₀ := Nat.pow_le_pow_right (by norm_num) hl
  rw [pow_succ]
  linarith [hK.depth.2.1]

theorem w922101 {K : v479324 A n} (hK : K.w306008) (hD : w508206) {N : ℕ} {g : ℝ} {l : ℕ}
    {s : w456370 A n} (hl : l < K.j₀) (I : w620518 K N g l s) :
    w620518 K N g (l + 1) (next K s) := by
  have hc : 2 * s.c ≤ K.Q ^ 60 := by
    have h₁ : 2 ^ (l + 1 + 1) ≤ 4 * K.Q ^ 42 := w089393 hK hl
    have h₂ := hK.w695891 (i := 42) (j := 60) (by norm_num)
    have h₃ : 2 ^ (l + 1 + 1) = 2 * 2 ^ (l + 1) := by rw [pow_succ, mul_comm]
    linarith [I.w361913]
  obtain ⟨g', Z', w651147, hrep, w156420⟩ := hD K hK s.Z s.z s.w s.a s.y s.e 100 s.c I.w024166 I.rep hc
  obtain ⟨h₁, h₂, h₃⟩ := w782444 ⟨(g', Z'), w651147, hrep, w156420⟩
  refine ⟨h₁, ?_, ?_, h₂, ?_, ?_, ?_⟩
  · rintro (α | α) <;> exact I.size α
  · change Fintype.card (s.V ⊕ s.V) ≤ 2 ^ (l + 1) * N
    rw [Fintype.card_sum, pow_succ]
    linarith [I.card]
  · change 2 * s.e + 1 + 1 = 2 ^ (l + 1) * (K.w485201 60 + 1)
    rw [pow_succ]
    linear_combination 2 * I.err
  · change 2 * s.c + 1 + 1 = 2 ^ (l + 1 + 1)
    rw [pow_succ 2 (l + 1)]
    linarith [I.w361913]
  · change w113447 K.S (w272303 s.a s.a) 0 = √2 ^ (l + 1) * g
    rw [h₃, I.gram, pow_succ]
    ring

theorem w291401 {K : v479324 A n} (hK : K.w306008) (hD : w508206) {N : ℕ} {g : ℝ} {s₀ : w456370 A n}
    (h₀ : w620518 K N g 0 s₀) : ∀ l ≤ K.j₀, w620518 K N g l (w767405 K s₀ l)
  | 0, _ => h₀
  | l + 1, hl => w922101 hK hD hl (w291401 hK hD h₀ l (Nat.le_of_succ_le hl))

theorem w399857 {K : v479324 A n} (hK : K.w306008) (hM : w357589) (hB : w346647) (hR : w035077)
    {N : ℕ} (hN : N ≤ K.Q ^ 15 * 2 ^ K.r) {g : ℝ} {l : ℕ} {s : w456370 A n} (hl : l ≤ K.j₀)
    (I : w620518 K N g l s) :
    K.w143539 (K.Q ^ 43) s.y ∧ w225675 s.y.w219048 ≤ √2 ^ l * g + 2 ^ l * (2 * K.w485201 60) := by
  have h₄ := w089393 hK hl
  have w175263 := hK.w695891 (i := 42) (j := 43) (by norm_num)
  have w813752 := hK.w695891 (i := 42) (j := 59) (by norm_num)
  have w235543 := hK.w695891 (i := 57) (j := 60) (by norm_num)
  have w810971 := I.w361913
  refine ⟨(hM K hK).mono s.c _ s.y I.rep.1 (by linarith), ?_⟩
  have hcard : Fintype.card s.V ≤ K.Q ^ 60 * 2 ^ K.r := by
    have h₁ : 2 ^ l ≤ 2 ^ K.j₀ := Nat.pow_le_pow_right (by norm_num) hl
    calc Fintype.card s.V ≤ 2 ^ l * N := I.card
      _ ≤ 2 ^ K.j₀ * (K.Q ^ 15 * 2 ^ K.r) := Nat.mul_le_mul h₁ hN
      _ ≤ 2 * K.Q ^ 42 * (K.Q ^ 15 * 2 ^ K.r) := Nat.mul_le_mul_right _ hK.depth.2.1
      _ = 2 * K.Q ^ 57 * 2 ^ K.r := by ring
      _ ≤ K.Q ^ 60 * 2 ^ K.r := Nat.mul_le_mul_right _ (by linarith [Nat.zero_le (K.Q ^ 57)])
  have w887369 := ((hB K hK).1 s.Z s.z 10 I.w024166 I.size hcard (by norm_num)).1
  have w254702 := (hR K hK s.Z s.w s.a s.a s.y s.y s.e s.e 100 100 s.c s.c w887369 I.rep I.rep
    (by norm_num) (by norm_num) (by linarith)).2.2.1
  have w270717 := hK.w829988 (i := 60) le_rfl
  have h2 : (0 : ℝ) ≤ 2 ^ l := by positivity
  have hmul := mul_le_mul_of_nonneg_left w270717 h2
  have w032394 := I.err
  rw [I.gram] at w254702
  linarith [(abs_sub_le_iff.1 w254702).1]

end w895936

open w895936 in
theorem w306193 : w986132 := by
  intro hM _ hB hR hD A n K hK 𝒜 σ _ _ _ _ Z z w a y w651147 hsize hcard hrep
  let s₀ : w456370 A n := ⟨𝒜, σ, inferInstance, inferInstance, inferInstance, inferInstance,
    Z, z, w, a, y, K.w485201 60, 1⟩
  have h₀ : w620518 K (K.Q ^ 15 * 2 ^ K.r) (w113447 K.S a 0) 0 s₀ :=
    ⟨w651147, hsize, by simpa using hcard, hrep, by simp [s₀], by simp [s₀], by simp [s₀]⟩
  refine ⟨fun l => (w767405 K s₀ l).y, fun l => (v918387 K (w767405 K s₀ l)).1, rfl, fun _ => rfl, ?_⟩
  intro l hl
  exact w399857 hK hM hB hR le_rfl hl (w291401 hK hD h₀ l hl)

end w439130.w906888.w682013.v992012

end

end

section

open scoped NNReal
noncomputable section
namespace w439130.w906888.w682013.v992012
open w439130.E.w816080 (w544844 v987712)
open w439130.E (v936915 w932892 w060389)
open w357961 w903466

private theorem w091283 {L : Type*} [w694147 L] (u v : w560912 L) : u.w219048 ⊞₂ v.w219048 = (u ⊞₂ v).w219048 := by
  rw [w560912.w219048, w560912.w219048, w560912.w219048, w560912.w861523, w903466.w661912, w560912.w861523, w903466.w661912,
    w560912.w028171, w560912.w115079, neg_add_rev]

private theorem w443053 {a v e s k δ : ℝ} (a0 : 0 ≤ a) (v0 : 0 ≤ v) (e0 : 0 ≤ e) (e1 : e ≤ 1)
    (w450000 : 0 ≤ k)
    (δ0 : 0 ≤ δ) (w291978 : v ^ 2 = a ^ 2 + k ^ 2 * e ^ 2 + 2 * (k * s)) (hcs : s ≤ e * a) :
    -a ^ 2 + δ * a + v * a + δ * v ≤ k * s + k ^ 2 / 2 + δ * (2 * a + k) := by
  have w099518 : k * s ≤ k * (e * a) := mul_le_mul_of_nonneg_left hcs w450000
  have h1 : v ^ 2 ≤ (a + k * e) ^ 2 := by nlinarith
  have w579066 : 0 ≤ a + k * e := add_nonneg a0 (mul_nonneg w450000 e0)
  have h2 : v ≤ a + k * e := by nlinarith
  have w759457 : k * e ≤ k := mul_le_of_le_one_right w450000 e1
  have w441559 : k ^ 2 * e ^ 2 ≤ k ^ 2 := mul_le_of_le_one_right (sq_nonneg k) (pow_le_one₀ e0 e1)
  have w527969 : δ * v ≤ δ * (a + k) := mul_le_mul_of_nonneg_left (by linarith) δ0
  nlinarith [sq_nonneg (v - a)]

theorem w468892 : w609971 := by
  intro A C J δ X Y q Λ p x T R k hB hR hk hx hxR hT hΛ hp w513829 hδ hdist hb hX hY
  show (k : ℝ) * A.w389865 q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * w530770 (w560912.v777704 T).w219048 x.w219048 + (k : ℝ) ^ 2 / 2 + δ * (2 * w225675 x.w219048 + k))
  have hX' : -A.w781854 q Λ (x ⊞₂ (k : ℝ≥0) • w560912.v777704 T) ≤ X := hX
  have hY' : A.w781854 q Λ x ≤ Y := hY
  have w598814 : Real.log q * dist p Λ ≤ J * (w225675 x.w219048 + δ) := hdist
  have hb' : Real.log q * (A.v132842 q).b x Λ + J * w225675 x.w219048 ^ 2 - δ * J * w225675 x.w219048 ≤
      Real.log q * (A.v132842 q).b x p := by
    rw [← w206583]; exact hb
  have hI : A.w152852 ((k : ℝ≥0) • w560912.v777704 T) := (v166225.w152852.v777704 hT).smul _
  have hIR : w904492.w327685 ((k : ℝ≥0) • w560912.v777704 T) R :=
    ((w075803.w885143.w211319 T).smul k).mono (by simpa using hk)
  have hind : A.w781854 q p ((k : ℝ≥0) • w560912.v777704 T) = -((k : ℝ) * A.w389865 q p T) := by
    rw [hB.ind q p T (k : ℝ≥0) hp, NNReal.coe_natCast]
  have w046396 : A.w781854 q p (x ⊞₂ (k : ℝ≥0) • w560912.v777704 T) ≤
      A.w781854 q p x + A.w781854 q p ((k : ℝ≥0) • w560912.v777704 T) + C * R * Real.log (2 * R) :=
    hB.box q p x ((k : ℝ≥0) • w560912.v777704 T) R hp hR hx hI hxR hIR
  have hlip : |A.w781854 q p (x ⊞₂ (k : ℝ≥0) • w560912.v777704 T) - A.w781854 q Λ (x ⊞₂ (k : ℝ≥0) • w560912.v777704 T)| ≤
      Real.log q * (w225675 (x ⊞₂ (k : ℝ≥0) • w560912.v777704 T).w219048 * dist p Λ) :=
    (hB.w994276 q p Λ hp hΛ).2.1 _
  have w760735 := (abs_le.1 hlip).1
  have hxp : A.w781854 q p x = A.w781854 q Λ x + Real.log q * ((A.v132842 q).b x Λ - (A.v132842 q).b x p) := by
    unfold v166225.w781854; ring
  have e1 : w225675 (w560912.v777704 T).w219048 ≤ 1 := by
    have hm : w357961.v296260 (A.M.Sub Unit) = 1 := A.v296260
    have w694196 := (w075803.w885143.w211319 (M := A.M) T).w694196.w847700
        (Nat.cast_nonneg _) hm.le
    exact (w560912.w257955 hm _).trans (by simpa using w694196)
  have hV : (x ⊞₂ (k : ℝ≥0) • w560912.v777704 T).w219048 = x.w219048 ⊞₂ (k : ℝ≥0) • (w560912.v777704 T).w219048 := by
    rw [← w091283, w560912.w500733]
  have w291978 : w225675 (x ⊞₂ (k : ℝ≥0) • w560912.v777704 T).w219048 ^ 2 =
      w225675 x.w219048 ^ 2 + (k : ℝ) ^ 2 * w225675 (w560912.v777704 T).w219048 ^ 2 + 2 *
              ((k : ℝ) * w530770 (w560912.v777704 T).w219048 x.w219048) := by
    rw [hV, w909958, w889675, w659468, w044525 x.w219048, NNReal.coe_natCast, mul_pow]
  have hcs : w530770 (w560912.v777704 T).w219048 x.w219048 ≤ w225675 x.w219048 * w225675 (w560912.v777704 T).w219048 :=
    (le_abs_self _).trans ((w248048 _ _).trans_eq (mul_comm _ _))
  set a := w225675 x.w219048
  set v := w225675 (x ⊞₂ (k : ℝ≥0) • w560912.v777704 T).w219048
  set e := w225675 (w560912.v777704 T).w219048
  set s := w530770 (w560912.v777704 T).w219048 x.w219048
  have a0 : 0 ≤ a := w603083 _
  have v0 : 0 ≤ v := w603083 _
  have e0 : 0 ≤ e := w603083 _
  have w450000 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have key := w443053 a0 v0 e0 e1 w450000 hδ w291978 (by rw [mul_comm]; exact hcs)
  have w579496 := mul_le_mul_of_nonneg_left key w513829
  have w672845 := mul_le_mul_of_nonneg_left w598814 v0
  have w984379 : A.w781854 q p x ≤ Y - J * a ^ 2 + δ * J * a := by linarith
  have w525143 : -A.w781854 q p (x ⊞₂ (k : ℝ≥0) • w560912.v777704 T) ≤ X + v * (J * (a + δ)) := by linarith
  have w312687 : (k : ℝ) * A.w389865 q p T ≤
      A.w781854 q p x - A.w781854 q p (x ⊞₂ (k : ℝ≥0) • w560912.v777704 T) + C * R * Real.log (2 * R) := by
        linarith
  linarith

end w439130.w906888.w682013.v992012

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w439130.E.w816080 (w544844 v987712)
open w439130.E (v936915 w932892 w060389)
open w357961 w357961.w075803 w903466

private theorem w457557 {A : v166225} (g : w354531) (T : A.M.Sub Unit) :
    A.tow058570.v481252 g (w560912.v777704 T) = w560912.v777704 (A.w362792 g T) := by
  refine w560912.ext (funext fun a => ?_)
  rw [A.tow058570.w372066]
  simp only [w560912.w340612]
  split_ifs <;> simp [v166225.w362792]

private theorem w656091 {A : v166225} (g : w354531) (y : A.M.F) :
    A.tow058570.v481252 g y.w219048 = (A.tow058570.v481252 g y).w219048 := by
  show A.tow058570.v481252 g (y.v933416 (-y.v463997)) =
    (A.tow058570.v481252 g y).v933416 (-(A.tow058570.v481252 g y).v463997)
  rw [A.tow058570.w136304, A.tow058570.w882102]

private theorem w955783 {A : v166225} (g : w354531) (S : A.M.Sub Unit) : A.w362792 g (A.w362792 g⁻¹ S) = S := by
  simp only [v166225.w362792]
  rw [← A.v089970.mul g g⁻¹ Unit S, mul_inv_cancel, A.v089970.one]

theorem w549109 : w782520 := by
  intro A C J c w094317 eL eg q Λ p g x x' S K w731930 hS hK hp w513829 hc hx' hU hL hg
  have hm : w357961.v296260 (A.M.Sub Unit) = 1 := A.v296260
  have w962639 : A.w362792 g (A.w362792 g⁻¹ S) = S := w955783 g S
  have w553530 : A.v968609 (A.w362792 g⁻¹ S) := hS.v089970 g⁻¹
  have w748634 := (w731930.w853319 q p S K hS hK).2
  have w246692 := hU (S ⊔ K) (Or.inl rfl)
  have w895684 := hU (S ⊓ K) (Or.inr rfl)
  have w988597 := hL K
  have w936478 := hL (A.w362792 g⁻¹ S)
  have w417123 := (w731930.inv q g p).1 _ w553530
  have w117635 := (w731930.inv q g Λ).1 _ w553530
  rw [w962639] at w417123 w117635
  have hgp : (A.v132842 q).w907786 (g • p) = 0 := by rw [(A.w713460 q g p).1]; exact hp
  have t2 := (w731930.w994276 q (g • p) p hgp hp).1 S
  have w740169 := (abs_le.1 t2).2
  have e1 : ∀ T : A.M.Sub Unit, w530770 (w560912.v777704 T).w219048 x.w219048 = w530770 (w560912.v777704 T) x - val T * x.v463997 :=
      fun T => by
    rw [w560912.w401340 hm, w560912.w489059]
  have w526586 : w530770 (w560912.v777704 (A.w362792 g⁻¹ S)).w219048 x.w219048 = w530770 (w560912.v777704 S) (g • x) - val S * x.v463997 := by
    rw [← A.tow058570.w808764 g, w656091, w656091, w457557, w962639, w560912.w401340 hm,
        w560912.w489059,
      A.tow058570.w882102]
    rfl
  have w557086 := w560912.w493756 (le_sup_right : K ≤ S ⊔ K) hc
  have w576080 := w560912.w780691 (inf_le_left : S ⊓ K ≤ S) hx'
  have n1 := w000746 (w560912.v777704 S) x' x
  have w570428 := w000746 (w560912.v777704 (S ⊓ K)) x x'
  have w074350 := w000746 (w560912.v777704 S) x (g • x)
  have w747348 := w357961.w080701.w936444.w345654 hm S
  have w583709 := w357961.w080701.w936444.w345654 hm (S ⊓ K)
  have d1 : w225675 (w560912.v777704 S) * dist x' x ≤ dist x x' := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg w747348
  have d2 : w225675 (w560912.v777704 (S ⊓ K)) * dist x x' ≤ dist x x' := mul_le_of_le_one_left dist_nonneg w583709
  have d3 : w225675 (w560912.v777704 S) * dist x (g • x) ≤ dist (g • x) x := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg w747348
  have w245098 : val (S ⊔ K) * x.v463997 + val (S ⊓ K) * x.v463997 = val S * x.v463997 + val K * x.v463997 := by
    rw [← add_mul, ← add_mul, w919496.w391512]
  have hrel := w919496.w759258 S K
  have hB : w530770 (w560912.v777704 (S ⊔ K)).w219048 x.w219048 + w530770 (w560912.v777704 (S ⊓ K)).w219048 x.w219048 - w530770
      (w560912.v777704 K).w219048 x.w219048 -
      w530770 (w560912.v777704 (A.w362792 g⁻¹ S)).w219048 x.w219048 ≤
               c * w919496.rel S K + (dist (g • x) x + 2 * dist x x') := by
    rw [e1, e1, e1, w526586, hrel]
    linarith
  have hJB := mul_le_mul_of_nonneg_left hB w513829
  linarith

end w439130.w906888.w682013.v992012

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803
open w439130.E (v936915 w931289 w153885)
open w439130.G (w036615 w536022)

private theorem w469701 {β : Type} [Fintype β] {V : β → v936915} {w : β → ℝ} {I : Finset v642603}
    (h : w153885 V w I) : w931289 V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, w883264])⟩

private theorem w257927 {A : v166225} {n : ℕ} {K : v479324 A n} (hK : K.w306008) {σ : Type} {z : σ → ℝ}
    (hz : ∀ α, K.w922789 ≤ z α) (l : σ × K.C) : K.w922789 ≤ K.v687841 z l := by
  have hI : (l.2.card : ℝ) ≤ K.r := by
    exact_mod_cast (Finset.card_le_univ l.2).trans_eq (Fintype.card_fin _)
  have hoff : 0 ≤ v252340 K.x l.2 :=
    mul_nonneg (mul_nonneg zero_le_two hK.w846178.2.2.2.2.2) (sub_nonneg.2 hI)
  exact (hz l.1).trans (le_add_of_nonneg_right hoff)

theorem w885131 : w028047 := by
  intro w850199 w898679 w745768 w427422 A n ι _ _ K dep τ w592180 w353262
  obtain ⟨w007733, -, -, -, -, -, -, w101481, w087863, -⟩ := w439130.E.w730737
  have w727006 := w850199 K dep τ w592180.num w353262
  obtain ⟨w496742, I₁, -, w106164⟩ := w101481 (∅ : Finset v642603) (K.v687841 (v115716 K dep ∘ Sum.inl))
  obtain ⟨w694143, I₂, hdisj, w805796⟩ := w101481 I₁ (K.v687841 (v115716 K dep ∘ Sum.inr))
  have w146002 := w087863 w496742 (K.v687841 (v115716 K dep ∘ Sum.inl)) 0 0 w694143 (fun _ _ => 0)
    (K.v687841 (v115716 K dep ∘ Sum.inr)) (fun _ => 0) I₁ I₂ w805796 hdisj (by intro b x y h; rfl) w106164.1
    (w469701 w106164) (fun _ => le_rfl) (by simp [w357961.w080701.v780494])
  set Z : w529675 K dep × K.C → v936915 := Sum.elim w496742 w694143 ∘ Equiv.sumProdDistrib _ _ _ with w512847
  have w651147 : w931289 Z (K.v687841 (v115716 K dep)) 0 := by
    have := w007733 _ _ _ w146002 (Equiv.sumProdDistrib (w001217 K dep) (w536022 dep) K.C).toEmbedding
    convert this using 1
    · funext l ω
      rcases l with ⟨x | x, c⟩ <;> simp [w512847]
    · funext l
      rcases l with ⟨x | x, c⟩ <;> rfl
    · simp
  have w923137 : w931289 (Z ∘ Prod.map Sum.inl id) (K.v687841 (v115716 K dep ∘ Sum.inl)) 0 :=
    w007733 _ _ _ w651147 ⟨Prod.map Sum.inl id, Sum.inl_injective.prodMap Function.injective_id⟩
  have w040040 : w931289 (Z ∘ Prod.map (v929462 K dep τ) id) (K.v687841 (v115716 K dep ∘ v929462 K dep τ)) 0 :=
    w007733 _ _ _ w651147 ⟨Prod.map (v929462 K dep τ) id, w727006.w999859.prodMap Function.injective_id⟩
  obtain ⟨y₀, -, hy₀, -⟩ := w898679 K w592180 (Z ∘ Prod.map Sum.inl id) (v115716 K dep ∘ Sum.inl) (w959806 K dep τ)
    w923137 (fun x => (w727006.size (.inl x)).1) w727006.card.2.1 w727006.sum.1
  obtain ⟨yp, w181829, hyp, -⟩ := w898679 K w592180 Z (v115716 K dep) (w656684 K dep τ) w651147
    (fun x => (w727006.size x).1) w727006.card.1 w727006.sum.2.1
  have w384333 : ∀ α : w536022 dep, K.v074912 (v190655.int α) ((v115716 K dep ∘ v929462 K dep τ) α) := fun α => by
    rw [← w727006.kind.2 α]
    exact (w727006.size _).1
  choose Θ hΘ using fun ω => w898679 K w592180 (Z ∘ Prod.map (v929462 K dep τ) id) (v115716 K dep ∘ v929462 K dep τ)
    (w456816 K dep τ ω) w040040 w384333 w727006.card.2.2 (w727006.sum.2.2 ω)
  have ha0 : ∀ x : w529675 K dep × Fin n, x.1 ∉ Set.range Sum.inl → v604374 K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ h
    · exact absurd ⟨x, rfl⟩ h
    · rfl
  have w616343 : K.w765278 Z (K.w581994 _) (v604374 K dep τ) y₀ (K.w485201 60) 100 1 :=
    w745768 K w592180.num Sum.inl Z _ _ _ _ _ _ w651147.1 Sum.inl_injective (fun _ => rfl)
      (fun _ _ => rfl) ha0 hy₀
  have hcard : Fintype.card (w529675 K dep × K.C) ≤ K.Q ^ 15 * 2 ^ K.r := by
    rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ w727006.card.1
  obtain ⟨U, h, hU⟩ := w427422 K w592180.num Z (K.v687841 (v115716 K dep)) (K.w581994 _) (v604374 K dep τ) y₀ w651147
    (w257927 w592180.num fun x => (w727006.size x).2) hcard w616343
  exact ⟨{
    I := I₁
    I' := I₂
    Z := Z
    y₀ := y₀
    yp := yp
    Θ := Θ
    U := U
    h := h
    w821279 := hdisj
    w279447 := fun x c => w106164.1 (x, c)
    w993046 := fun x c => w805796.1 (x, c)
    w024166 := w651147
    w495615 := w040040
    w370594 := hy₀
    w595336 := w616343
    w377796 := ⟨w181829, hyp⟩
    w000284 := fun ω => (hΘ ω).2.1
    w801304 := fun ω => w745768 K w592180.num (v929462 K dep τ) Z _ _ _ _ _ _ w651147.1 w727006.w999859
      w727006.kind.2 (w727006.w806920 ω).1 (w727006.w806920 ω).2 (hΘ ω).2.1
    w427422 := hU }⟩

end w439130.w906888.w682013.v992012

end

end
