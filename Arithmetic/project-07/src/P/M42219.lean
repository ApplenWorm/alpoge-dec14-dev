module

public import P.M02841
import P.M94825
import P.M41147

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open Fintype (card)
noncomputable section
open W (F)

def Frame.ρ (w196953 : Frame) (h i : ℕ) : ℝ := 2 * (2 * (w196953.D * h) + 1) ^ i

section
variable {Z T w117843 w806123 : Type} [Fintype Z] [Fintype T]
structure w632472 (D i c : ℕ) (n : ℝ) (L : w117843 → w806123 → Z → T → T → w654877) : Prop where
  f670928 : ∀ xl w804753 z w344057 tr, w988864 0 i (L xl w804753 z w344057 tr)
  norm : ∀ xl w804753, ∑ z, ∑ w344057, ∑ tr, w225675 D (L xl w804753 z w344057 tr) ≤ 2 ^ c
  left : w459961 n fun (p : w117843 × T) (q : w806123 × Z × T) => L p.1 q.1 q.2.1 p.2 q.2.2
  right : w459961 n fun (p : w117843 × Z × T) (q : w806123 × T) => L p.1 q.1 p.2.1 p.2.2 q.2
def w853230 (L : w117843 → w806123 → Z → T → T → w654877) (Φ : Z → T → T → w654877) (xl : w117843) (w804753 : w806123) : w654877 :=
  ∑ z, ∑ w344057, ∑ tr, L xl w804753 z w344057 tr * Φ z w344057 tr
end

def w623087 {w117843 w806123 : Type} [Fintype w806123] (s h k : ℕ) (r : ℝ) (A B : w117843 → w806123 → ℚ) : Prop :=
  ∃ w806956 : Matrix w117843 w806123 ℚ, (w806956.rank : ℝ) ≤ r ∧ (∀ x y, |w806956 x y| ≤ k * 2 ^ (h + 1)) ∧
    ∀ x y, w217070 (2 * k / 2 ^ s) (A x y) (B x y + w806956 x y)

namespace w623087
variable {w117843 w806123 : Type} [Fintype w806123] {s h k k' : ℕ} {r r' : ℝ} {A B C : w117843 → w806123 → ℚ}
lemma mono (H : w623087 s h k r A B) (e : r ≤ r') : w623087 s h k r' A B := H.imp fun _ a => ⟨a.1.trans e, a.2⟩
lemma w810325 (hr : 0 ≤ r) (H : ∀ x y, w217070 (2 * k / 2 ^ s) (A x y) (B x y)) : w623087 s h k r A B :=
  ⟨0, by simpa using hr, fun x y => by simp only [Matrix.zero_apply, abs_zero]; positivity,
    fun x y => by simpa using H x y⟩
lemma v712382 (hr : 0 ≤ r) (H : ∀ x y, A x y = B x y) : w623087 s h k r A B :=
  w810325 hr fun x y => H x y ▸ w217070.v419109 (by positivity) _
lemma congr {A' B' : w117843 → w806123 → ℚ} (H : w623087 s h k r A B) (e : ∀ x y, A' x y = A x y) (e' : ∀ x y, B' x y = B x y) :
    w623087 s h k r A' B' := by
  rwa [show A' = A from funext₂ e, show B' = B from funext₂ e']
lemma trans (H : w623087 s h k r A B) (H' : w623087 s h k' r' B C) : w623087 s h (k + k') (r + r') A C := by
  obtain ⟨M, r1, a1, c1⟩ := H
  obtain ⟨M', r2, a2, c2⟩ := H'
  refine ⟨M' + M, ?_, fun x y => ?_, fun x y => ?_⟩
  · have : ((M' + M).rank : ℝ) ≤ M'.rank + M.rank := by exact_mod_cast w482741 M' M
    linarith
  · have := abs_add_le (M' x y) (M x y)
    rw [Matrix.add_apply, Nat.cast_add, add_mul]
    linarith [a1 x y, a2 x y]
  · rw [Matrix.add_apply, ← add_assoc]
    refine ((c1 x y).trans ((c2 x y).v815015 _)).mono (le_of_eq ?_)
    push_cast
    ring
end w623087

lemma Frame.w192585 (w196953 : Frame) (h i : ℕ) : 0 ≤ w196953.ρ h i := by
  unfold Frame.ρ
  positivity
lemma Frame.w826198 (w196953 : Frame) (h : ℕ) {i j : ℕ} (e : i ≤ j) : w196953.ρ h i ≤ w196953.ρ h j :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) e) zero_le_two

section
variable {Z T w117843 w806123 : Type} [Fintype Z] [Fintype T] {D i i' c c' m : ℕ} {n : ℝ} {L : w117843 → w806123 → Z → T → T → w654877}
  {Φ : Z → T → T → w654877}
lemma w632472.mono (H : w632472 D i c n L) (e : i ≤ i') (e' : c ≤ c') : w632472 D i' c' n L :=
  ⟨fun xl w804753 z a b => (H.f670928 xl w804753 z a b).mono le_rfl e,
    fun xl w804753 => (H.norm xl w804753).trans (pow_le_pow_right₀ one_le_two e'), H.left, H.right⟩
lemma w632472.v479103 (H : w632472 D i c n L) : 0 ≤ n := H.left.v479103
private lemma w632472.w252979 (H : w632472 D i c n L) (w196953 : Frame) (h j k : ℕ) :
    0 ≤ k * w196953.ρ h j * n * card T / 2 ^ w196953.Δ := by
  have := H.v479103
  have := w196953.w192585 h j
  positivity
lemma w632472.w808967 (H : w632472 D i c n L) (e : i ≤ i') (he : ∀ z a b, w988864 0 i' (Φ z a b)) (xl w804753) :
    w988864 0 i' (w853230 L Φ xl w804753) :=
  w988864.v078602 fun z _ => w988864.v078602 fun a _ => w988864.v078602 fun b _ => ((H.f670928 xl w804753 z a b).mono le_rfl e).mul (he z a b)
private lemma w190631 (xl w804753) : w853230 L Φ xl w804753 = ∑ q : Z × T × T, L xl w804753 q.1 q.2.1 q.2.2 * Φ q.1 q.2.1 q.2.2 := by
  simp only [w853230, Fintype.sum_prod_type]
private lemma w632472.norm' (H : w632472 D i c n L) (xl w804753) : ∑ q : Z × T × T, w225675 D (L xl w804753 q.1 q.2.1 q.2.2) ≤ 2 ^ c := by
  simpa only [Fintype.sum_prod_type] using H.norm xl w804753
lemma w632472.w392434 (H : w632472 D i c n L) (hn : ∀ z a b, w225675 D (Φ z a b) ≤ 2 ^ m) (xl w804753) :
    w225675 D (w853230 L Φ xl w804753) ≤ 2 ^ (c + m) := by
  rw [w190631]
  refine (w645316 _ _).trans ?_
  simpa using w247386 (M := fun q (_ : Unit) => Φ q.1 q.2.1 q.2.2) (H.norm' xl w804753) fun q => by
    simpa using hn _ _ _
private lemma w810091 {Y : Type} [Fintype Y] (M G : Z → T → T → Y → w654877) (xl w804753) :
    w853230 L (fun z a b => ∑ y, M z a b y * G z a b y) xl w804753 = ∑ q : (Z × T × T) × Y,
      L xl w804753 q.1.1 q.1.2.1 q.1.2.2 * M q.1.1 q.1.2.1 q.1.2.2 q.2 * G q.1.1 q.1.2.1 q.1.2.2 q.2 := by
  simp only [w853230, Fintype.sum_prod_type, mul_sum, mul_assoc]
private lemma w632472.v750086 {Y : Type} [Fintype Y] (H : w632472 D i c n L) {M : Z → T → T → Y → w654877}
    (hn : ∀ z a b, ∑ y, w225675 D (M z a b y) ≤ 2 ^ m) (xl w804753) : ∑ q : (Z × T × T) × Y,
      w225675 D (L xl w804753 q.1.1 q.1.2.1 q.1.2.2 * M q.1.1 q.1.2.1 q.1.2.2 q.2) ≤ 2 ^ (c + m) := by
  rw [Fintype.sum_prod_type]
  exact w247386 (L := fun q : Z × T × T => L xl w804753 q.1 q.2.1 q.2.2)
    (M := fun q y => M q.1 q.2.1 q.2.2 y) (H.norm' xl w804753) fun q => hn q.1 q.2.1 q.2.2
private lemma w632472.w850794 {n' : ℝ} (H : w632472 D i c n L) (hl : w459961 n' fun a (q : Z × T) => Φ q.1 a q.2) :
    w459961 (n * n') (w853230 L Φ) :=
  (H.left.mul (hl.comp Prod.snd Prod.snd)).v078602.congr fun xl w804753 => by
    simp only [w853230, Fintype.sum_prod_type]
    exact sum_comm
private lemma w632472.w771709 {n' : ℝ} (H : w632472 D i c n L) (hr : w459961 n' fun (q : Z × T) b => Φ q.1 q.2 b) :
    w459961 (n * n') (w853230 L Φ) :=
  (H.right.mul (hr.comp Prod.snd Prod.snd)).v078602.congr fun xl w804753 => by simp only [w853230, Fintype.sum_prod_type]
private lemma w632472.w259388 [Fintype w117843] [Fintype w806123] {H : ℕ → ℕ} {h : ℕ} {n' : ℝ} (hL : w632472 D i c n L) (hD : 0 < D)
    (hi : 1 ≤ i) (he : ∀ z a b, w988864 0 i (Φ z a b)) (hn : ∀ z a b, w225675 D (Φ z a b) ≤ 2 ^ m) (hc : c + m ≤ h)
    (hw : w459961 n' (w853230 L Φ)) :
    ((Matrix.of fun x y => w403448 H i (w853230 L Φ x y)).rank : ℝ) ≤ (2 * (D * h) + 1) ^ i * n' ∧
      ∀ x y, |w403448 H i (w853230 L Φ x y)| ≤ 2 ^ h := by
  have hn' x y : w225675 D (w853230 L Φ x y) ≤ 2 ^ h := (hL.w392434 hn x y).trans (pow_le_pow_right₀ one_le_two hc)
  refine ⟨?_, fun x y => ?_⟩
  · simpa only [Nat.cast_mul, w403448] using
      w493864 (d := D * h) (w492065 H i) _ hw (hL.w808967 le_rfl he) fun x y e => w417895 hD (hn' x y)
  · exact_mod_cast (w891565 (H := H) hi (hL.w808967 le_rfl he x y)).trans (hn' x y)
end

section
variable {Z Z' T T' A w117843 w806123 : Type} [Fintype Z] [Fintype Z'] [Fintype T] [Fintype T'] [Fintype A] {D i c m : ℕ}
  {n : ℝ} {L : w117843 → w806123 → Z' → T' × T → T' × T → w654877} {M : Z' → T' → T' → A → w654877}
private def w280133 (L : w117843 → w806123 → Z' → T' × T → T' × T → w654877) (M : Z' → T' → T' → A → w654877)
    (r : Z' → T' → T' → A → Z) (xl : w117843) (w804753 : w806123) (z : Z) (a b : T) : w654877 :=
  w616839 (fun q : (Z' × T' × T') × A => L xl w804753 q.1.1 (q.1.2.1, a) (q.1.2.2, b) * M q.1.1 q.1.2.1 q.1.2.2 q.2)
    (fun q => r q.1.1 q.1.2.1 q.1.2.2 q.2) z

private lemma w308953 (r : Z' → T' → T' → A → Z) (Φ : Z → T → T → w654877) (xl w804753) :
    w853230 L (fun z a b => ∑ y, M z a.1 b.1 y * Φ (r z a.1 b.1 y) a.2 b.2) xl w804753 = w853230 (w280133 L M r) Φ xl w804753 := by
  rw [w810091, w106939, w853230]
  refine Eq.symm ((w836497 _).trans ?_)
  simp only [w280133, w491179]

private lemma w632472.v586620 (H : w632472 D i c n L) (r : Z' → T' → T' → A → Z) (he : ∀ z a b y, w988864 0 i (M z a b y))
    (hn : ∀ z a b, ∑ y, w225675 D (M z a b y) ≤ 2 ^ m) : w632472 D i (c + m) (card T' * n) (w280133 L M r) where
  f670928 xl w804753 z a b := w555572 (fun _ => (H.f670928 _ _ _ _ _).mul (he _ _ _ _)) _ _
  norm xl w804753 := by
    have := H.v750086 (M := fun z a b y => M z a.1 b.1 y) (fun z a b => hn z a.1 b.1) xl w804753
    rw [w106939] at this
    rw [w836497]
    exact (sum_le_sum fun a _ => sum_le_sum fun b _ => w475548 _ _).trans this
  left := (w459961.w982453 fun a' : T' => w459961.v541608 (Y' := Z' × T' × A)
      ((H.left.comp (fun p => (p.1, a', p.2)) fun q => (q.1.1, q.2.1, q.2.2.1, q.1.2.2)).v229617 fun q =>
        M q.2.1 a' q.2.2.1 q.2.2.2 * v777704 (q.1.2.1 = r q.2.1 a' q.2.2.1 q.2.2.2))).congr fun p q => by
    simp only [w280133, w616839, Fintype.sum_prod_type, mul_comm (v777704 _), mul_assoc]
    exact sum_comm
  right := (w459961.w982453 fun b' : T' => w459961.v541608 (Y' := Z' × T' × A)
      ((H.right.swap.comp (fun q => (q.1, b', q.2)) fun p => (p.1.1, p.2.1, p.2.2.1, p.1.2.2)).v229617 fun p =>
        M p.2.1 p.2.2.1 b' p.2.2.2 * v777704 (p.1.2.1 = r p.2.1 p.2.2.1 b' p.2.2.2))).swap.congr fun p q => by
    simp only [w280133, w616839, Fintype.sum_prod_type, mul_comm (v777704 _), mul_assoc]
    exact (w836497 _).symm
end

def w379601 (w196953 : Frame) (h i k c : ℕ) {Z T : Type} [Fintype Z] [Fintype T] (Φ Φ' : Z → T → T → w654877) : Prop :=
  ∀ (w117843 w806123 : Type) [Fintype w117843] [Fintype w806123] (n : ℝ) (L : w117843 → w806123 → Z → T → T → w654877), w632472 w196953.D i c n L →
    w623087 w196953.s h k (k * w196953.ρ h (i + k) * n * card T / 2 ^ w196953.Δ)
      (fun xl w804753 => w403448 w196953.H i (w853230 L Φ xl w804753)) fun xl w804753 => w403448 w196953.H (i + k) (w853230 L Φ' xl w804753)

namespace w379601
variable {w196953 : Frame} {h i k k' c c' : ℕ} {Z Z' T T' : Type} [Fintype Z] [Fintype Z'] [Fintype T] [Fintype T']
  {Φ Φ' w062325 : Z → T → T → w654877}
lemma v419109 (Φ : Z → T → T → w654877) : w379601 w196953 h i 0 c Φ Φ :=
  fun _ _ _ _ _ _ hL => .v712382 (hL.w252979 ..) fun _ _ => rfl
lemma mono (H : w379601 w196953 h i k c Φ Φ') (e : c' ≤ c) : w379601 w196953 h i k c' Φ Φ' :=
  fun _ _ _ _ n L hL => H _ _ n L (hL.mono le_rfl e)
lemma congr {Ψ w306442} (H : w379601 w196953 h i k c Φ Φ') (e : ∀ z a b, Ψ z a b = Φ z a b) (e' : ∀ z a b, w306442 z a b = Φ' z a b) :
    w379601 w196953 h i k c Ψ w306442 := by
  rwa [show Ψ = Φ from funext₃ e, show w306442 = Φ' from funext₃ e']
lemma trans (H : w379601 w196953 h i k c Φ Φ') (H' : w379601 w196953 h (i + k) k' c Φ' w062325) : w379601 w196953 h i (k + k') c Φ w062325 := by
  intro w117843 w806123 _ _ n L hL
  rw [← add_assoc]
  refine ((H _ _ n L hL).trans (H' _ _ n L (hL.mono (Nat.le_add_right ..) le_rfl))).mono ?_
  have := hL.v479103
  rw [Nat.cast_add, add_mul, add_mul, add_mul, add_div]
  gcongr
  exact w196953.w826198 h (Nat.le_add_right ..)
lemma v125779 {h'} (hF : w196953.Flat i (i + k) h') (he : ∀ z a b, w988864 0 i (Φ z a b)) : w379601 w196953 h i k c Φ Φ :=
  fun _ _ _ _ _ _ hL => .v712382 (hL.w252979 ..) fun xl w804753 => (w343129 hF (hL.w808967 le_rfl he xl w804753)).symm
lemma w130823 {m h'} (hF : w196953.Flat i (i + 1) h') (hE : ∀ z a b, w908819 i (Φ' z a b) (Φ z a b))
    (he : ∀ z a b, w988864 0 (i + 1) (Φ' z a b)) (hn : ∀ z a b, w225675 w196953.D (Φ' z a b) ≤ 2 ^ m) (hc : c + m + w196953.s ≤ h') :
    w379601 w196953 h i 1 c Φ Φ' := by
  refine fun _ _ _ _ n L hL => .w810325 (hL.w252979 ..) fun xl w804753 => ?_
  have e : w403448 w196953.H i (w853230 L Φ xl w804753) = w403448 w196953.H i (w853230 L Φ' xl w804753) := by
    have := (w908819.v078602 (s := univ) fun z _ => w908819.v078602 (s := univ) fun a _ => w908819.v078602 (s := univ) fun b _ =>
      (w908819.v419109 (L xl w804753 z a b)).mul (hE z a b)).w403448 (H := w196953.H) 1
    simpa only [one_mul, w853230] using this.symm
  rw [e]
  refine (trunc (s := w196953.s) (hL.w808967 i.le_succ he xl w804753) (hL.w392434 hn xl w804753) ?_).mono ?_
  · exact hc.trans (hF.w599225 le_rfl i.lt_succ_self).2.2
  · gcongr
    norm_num
lemma v891008 {Y U : Type} [Fintype Y] [Fintype U] {m u σ h' : ℕ} {p : w049791} (hF : w196953.Flat i (i + 1) h')
    (L : Z → T → T → Y → w654877) (I : Z → T → T → Y → U → Prop) (g : Z → T → T → Y → U → w599270 → w654877)
    (hL : ∀ z a b y, w988864 0 i (L z a b y)) (hn : ∀ z a b, ∑ y, w225675 w196953.D (L z a b y) ≤ 2 ^ m)
    (hg : ∀ z a b y u, w279396 w196953.D i p (I z a b y u) (g z a b y u)) (hU : card U ≤ u)
    (hc : c + m + u * (p.m + 2) + w196953.s ≤ h') (hp : p.w077896 h' u σ) :
    w379601 w196953 h i 1 c (fun z a b => ∑ y, L z a b y * ∏ u, v777704 (I z a b y u))
      fun z a b => ∑ y, L z a b y * ∑ st : U → w599270, v777704 (w528058 σ st) * ∏ u, g z a b y u (st u) := by
  refine fun _ _ _ _ n L' hL' => .w810325 (hL'.w252979 ..) fun xl w804753 => ?_
  obtain ⟨h1, h2, h3⟩ := hF.w599225 le_rfl i.lt_succ_self
  rw [w810091, w810091, Nat.cast_one, mul_one]
  exact w736997 _ (fun q : (Z × T × T) × Y => I q.1.1 q.1.2.1 q.1.2.2 q.2) (fun q => g q.1.1 q.1.2.1 q.1.2.2 q.2)
    h1 h2 h3 (fun q => (hL'.f670928 _ _ _ _ _).mul (hL _ _ _ _)) (hL'.v750086 hn xl w804753) (fun q u => hg ..) hU hc hp
lemma drop {m : ℕ} {w407988 w927134 : Z → T → T → w654877} (hF : w196953.Flat i (i + 1) h)
    (e : ∀ z a b, Φ z a b = Φ' z a b + w407988 z a b + w927134 z a b)
    (he : ∀ z a b, w988864 0 i (Φ' z a b) ∧ w988864 0 i (w407988 z a b) ∧ w988864 0 i (w927134 z a b))
    (hn : ∀ z a b, w225675 w196953.D (w407988 z a b) ≤ 2 ^ m ∧ w225675 w196953.D (w927134 z a b) ≤ 2 ^ m) (hc : c + m ≤ h)
    (hl : w459961 (card T / 2 ^ w196953.Δ) fun a (q : Z × T) => w407988 q.1 a q.2)
    (hr : w459961 (card T / 2 ^ w196953.Δ) fun (q : Z × T) b => w927134 q.1 q.2 b) : w379601 w196953 h i 1 c Φ Φ' := by
  intro w117843 w806123 _ _ n L hL
  obtain ⟨r1, a1⟩ := hL.w259388 (H := w196953.H) w196953.w975546 hF.1 (fun z a b => (he z a b).2.1) (fun z a b => (hn z a b).1) hc
    (hL.w850794 hl)
  obtain ⟨r2, a2⟩ := hL.w259388 (H := w196953.H) w196953.w975546 hF.1 (fun z a b => (he z a b).2.2) (fun z a b => (hn z a b).2) hc
    (hL.w771709 hr)
  refine ⟨(.of fun x y => w403448 w196953.H i (w853230 L w407988 x y)) + .of fun x y => w403448 w196953.H i (w853230 L w927134 x y), ?_,
    fun x y => ?_, fun x y => ?_⟩
  · refine (Nat.cast_le.2 (w482741 _ _)).trans ?_
    have := hL.v479103
    calc _ ≤ w196953.ρ h i * n * card T / 2 ^ w196953.Δ := by
          rw [Nat.cast_add, Frame.ρ]
          refine (add_le_add r1 r2).trans (le_of_eq ?_)
          ring
      _ ≤ _ := by
          rw [Nat.cast_one, one_mul]
          gcongr
          exact w196953.w826198 h i.le_succ
  · refine (abs_add_le _ _).trans ((add_le_add (a1 x y) (a2 x y)).trans (le_of_eq ?_))
    push_cast
    ring
  · have split : w853230 L Φ x y = w853230 L Φ' x y + (w853230 L w407988 x y + w853230 L w927134 x y) := by
      simp only [w853230, e, mul_add, sum_add_distrib, add_assoc]
    simp only [Matrix.add_apply, Matrix.of_apply]
    rw [w343129 hF (hL.w808967 le_rfl (fun z a b => (he z a b).1) x y), split, w403448, w202668, w202668]
    exact w217070.v419109 (by positivity) _
lemma v586620 {A : Type} [Fintype A] {m : ℕ} (H : w379601 w196953 h i k (c + m) Φ Φ') (M : Z' → T' → T' → A → w654877)
    (r : Z' → T' → T' → A → Z) (he : ∀ z a b y, w988864 0 i (M z a b y))
    (hn : ∀ z a b, ∑ y, w225675 w196953.D (M z a b y) ≤ 2 ^ m) :
    w379601 w196953 h i k c (fun z (a b : T' × T) => ∑ y, M z a.1 b.1 y * Φ (r z a.1 b.1 y) a.2 b.2)
      fun z a b => ∑ y, M z a.1 b.1 y * Φ' (r z a.1 b.1 y) a.2 b.2 := by
  intro w117843 w806123 _ _ n L hL
  refine ((H _ _ _ _ (hL.v586620 r he hn)).congr (fun xl w804753 => ?_) fun xl w804753 => ?_).mono (le_of_eq ?_)
  · rw [w308953]
  · rw [w308953]
  · rw [Fintype.card_prod, Nat.cast_mul]
    ring
lemma v826170 (H : w379601 w196953 h i k c Φ Φ') (e : T' ≃ T) :
    w379601 w196953 h i k c (fun z a b => Φ z (e a) (e b)) fun z a b => Φ' z (e a) (e b) := by
  intro w117843 w806123 _ _ n L hL
  have hp (Ψ : Z → T → T → w654877) xl w804753 : w853230 L (fun z a b => Ψ z (e a) (e b)) xl w804753 =
      w853230 (fun xl w804753 z a b => L xl w804753 z (e.symm a) (e.symm b)) Ψ xl w804753 := by
    simp only [w853230, ← e.sum_comp, e.symm_apply_apply]
  have hL' : w632472 w196953.D i c n fun xl w804753 z a b => L xl w804753 z (e.symm a) (e.symm b) :=
    ⟨fun _ _ _ _ _ => hL.f670928 _ _ _ _ _, fun xl w804753 => by
      simpa only [← e.sum_comp, e.symm_apply_apply] using hL.norm xl w804753,
    hL.left.comp (fun p : w117843 × T => (p.1, e.symm p.2)) fun q : w806123 × Z × T => (q.1, q.2.1, e.symm q.2.2),
    hL.right.comp (fun p : w117843 × Z × T => (p.1, p.2.1, e.symm p.2.2)) fun q : w806123 × T => (q.1, e.symm q.2)⟩
  rw [Fintype.card_congr e]
  exact (H _ _ n _ hL').congr (fun xl w804753 => by rw [hp]) fun xl w804753 => by rw [hp]
end w379601

def v532100 {Γ w421579 O T w117843 w806123 : Type} [Fintype Γ] [Fintype w421579] {B : ℕ} (e : Fin B → (w421579 ≃ O × T))
    (Ll : Γ → w117843 → w421579 → w654877) (Lr : Γ → w806123 → w421579 → w654877) (w823596 : Fin B → Γ × O × O → T → T → w654877) (xl : w117843) (w804753 : w806123) : w654877 :=
  ∑ γ, ∑ sg : Fin (B + 1) → w421579, Ll γ xl (sg 0) * Lr γ w804753 (sg (.last B)) *
    ∏ c, w823596 c (γ, (e c (sg c.castSucc)).1, (e c (sg c.succ)).1) (e c (sg c.castSucc)).2 (e c (sg c.succ)).2

section
variable {Γ w421579 O T w117843 w806123 : Type} [Fintype Γ] [Fintype w421579] [Fintype O] [Fintype T]
private def v382616 (e : w421579 ≃ O × T) (C : Γ × O × O → T → T → w654877) (γ : Γ) (s s' : w421579) : w654877 :=
  C (γ, (e s).1, (e s').1) (e s).2 (e s').2
private def w610580 (e : w421579 ≃ O × T) (Ll : Γ → w117843 → w421579 → w654877) (R : Γ → w806123 → w421579 → w654877) (xl : w117843) (w804753 : w806123)
    (z : Γ × O × O) (a b : T) : w654877 := Ll z.1 xl (e.symm (z.2.1, a)) * R z.1 w804753 (e.symm (z.2.2, b))

private lemma w652763 {K : Type} [AddCommMonoid K] (e : w421579 ≃ O × T) (G : Γ → w421579 → w421579 → K) :
    ∑ z : Γ × O × O, ∑ a, ∑ b, G z.1 (e.symm (z.2.1, a)) (e.symm (z.2.2, b)) = ∑ γ, ∑ s, ∑ s', G γ s s' := by
  simp only [← e.symm.sum_comp, Fintype.sum_prod_type]
  exact sum_congr rfl fun γ _ => sum_congr rfl fun o _ => sum_comm

private lemma w567853 (e : w421579 ≃ O × T) (Ll : Γ → w117843 → w421579 → w654877) (R : Γ → w806123 → w421579 → w654877)
    (C : Γ × O × O → T → T → w654877) (xl w804753) :
    w853230 (w610580 e Ll R) C xl w804753 = ∑ γ, ∑ s', (∑ s, Ll γ xl s * v382616 e C γ s s') * R γ w804753 s' := by
  simp only [sum_mul]
  rw [sum_congr rfl fun γ _ => sum_comm, ← w652763 e]
  simp only [w853230, w610580, v382616, e.apply_symm_apply, mul_right_comm]

private lemma w295740 {D i g a b : ℕ} (e : w421579 ≃ O × T) {Ll : Γ → w117843 → w421579 → w654877} {R : Γ → w806123 → w421579 → w654877}
    (e1 : ∀ γ x s, w988864 0 i (Ll γ x s)) (e2 : ∀ γ x s, w988864 0 i (R γ x s)) (n1 : ∀ γ x s, w225675 D (Ll γ x s) ≤ 2 ^ a)
    (w570428 : ∀ γ x s, w225675 D (R γ x s) ≤ 2 ^ b) (hΓ : card Γ ≤ 2 ^ g) (hS : card w421579 ≤ 2 ^ g) :
    w632472 D i (g + g + g + (a + b)) (card (Γ × O)) (w610580 e Ll R) where
  f670928 _ _ _ _ _ := (e1 _ _ _).mul (e2 _ _ _)
  norm xl w804753 := by
    refine (w652763 e fun γ s s' => w225675 D (Ll γ xl s * R γ w804753 s')).le.trans ?_
    simp only [← Fintype.sum_prod_type']
    refine w243307 ?_ fun q => w186693 (n1 _ _ _) (w570428 _ _ _)
    simp only [Fintype.card_prod, pow_add, ← mul_assoc]
    gcongr
  left := w459961.index (fun (j : Γ × O) (p : w117843 × T) => Ll j.1 p.1 (e.symm (j.2, p.2)))
    (fun q : w806123 × (Γ × O × O) × T => R q.2.1.1 q.1 (e.symm (q.2.1.2.2, q.2.2))) fun q => (q.2.1.1, q.2.1.2.1)
  right := (w459961.index (fun (j : Γ × O) (q : w806123 × T) => R j.1 q.1 (e.symm (j.2, q.2)))
    (fun p : w117843 × (Γ × O × O) × T => Ll p.2.1.1 p.1 (e.symm (p.2.1.2.1, p.2.2)))
    fun p => (p.2.1.1, p.2.1.2.2)).swap.congr fun _ _ => mul_comm _ _

private lemma w743023 {w196953 : Frame} [Fintype w117843] [Fintype w806123] {B h i k c l m g : ℕ} (e : Fin B → (w421579 ≃ O × T))
    (Ll : Γ → w117843 → w421579 → w654877) (Lr : Γ → w806123 → w421579 → w654877) (w823596 w197798 : Fin B → Γ × O × O → T → T → w654877)
    (H : ∀ j, w379601 w196953 h (i + j.1 * k) k c (w823596 j) (w197798 j))
    (e1 : ∀ γ x s, w988864 0 i (Ll γ x s)) (e2 : ∀ γ x s, w988864 0 i (Lr γ x s)) (w694113 : ∀ j z a b, w988864 0 i (w823596 j z a b))
    (w033666 : ∀ j z a b, w988864 0 (i + (j.1 + 1) * k) (w197798 j z a b))
    (n1 : ∀ γ x s, w225675 w196953.D (Ll γ x s) ≤ 2 ^ l) (w570428 : ∀ γ x s, w225675 w196953.D (Lr γ x s) ≤ 2 ^ m)
    (w074350 : ∀ j z a b, w225675 w196953.D (w823596 j z a b) ≤ 2 ^ m) (w809400 : ∀ j z a b, w225675 w196953.D (w197798 j z a b) ≤ 2 ^ m)
    (hΓ : card Γ ≤ 2 ^ g) (hS : card w421579 ≤ 2 ^ g) (hc : l + 2 * g + B * (g + m) ≤ c) :
    w623087 w196953.s h (B * k) (B * k * w196953.ρ h (i + B * k) * card Γ * card w421579 / 2 ^ w196953.Δ)
      (fun xl w804753 => w403448 w196953.H i (∑ γ, ∑ s, Ll γ xl s * w375392 (fun j => v382616 (e j) (w823596 j) γ) (Lr γ w804753) s))
      fun xl w804753 => w403448 w196953.H (i + B * k)
        (∑ γ, ∑ s, Ll γ xl s * w375392 (fun j => v382616 (e j) (w197798 j) γ) (Lr γ w804753) s) := by
  induction B generalizing i l Ll with
  | zero => exact .v712382 (by simp) fun xl w804753 => by simp [w375392]
  | succ B ih =>
    have first := H 0 _ _ _ _ ((w295740 (e 0)
      (R := fun γ w804753 => w375392 (fun j : Fin B => v382616 (e j.succ) (w823596 j.succ) γ) (Lr γ w804753)) e1
      (fun γ x s => w979641 (fun _ _ _ => w694113 _ _ _ _) (e2 γ x) s) n1
      (fun γ x s => w576507 hS (fun _ _ _ => w074350 _ _ _ _) (w570428 γ x) s) hΓ hS).mono (Nat.le_add_right ..)
      (by rw [add_one_mul] at hc; omega))
    have hk : i ≤ i + k := Nat.le_add_right ..
    have w433116 := ih (i := i + k) (l := g + (l + m)) (fun j => e j.succ)
      (fun γ xl s' => ∑ s, Ll γ xl s * v382616 (e 0) (w197798 0) γ s s') (fun j => w823596 j.succ) (fun j => w197798 j.succ)
      (fun j => by convert H j.succ using 1; rw [Fin.val_succ]; ring)
      (fun γ x s' => w988864.v078602 fun s _ => ((e1 _ _ _).mono le_rfl hk).mul ((w033666 0 _ _ _).mono le_rfl (by simp)))
      (fun γ x s => (e2 γ x s).mono le_rfl hk) (fun j z a b => (w694113 _ z a b).mono le_rfl hk)
      (fun j z a b => (w033666 j.succ z a b).mono le_rfl (by rw [Fin.val_succ]; exact le_of_eq (by ring)))
      (fun γ x s' => (w645316 _ _).trans
        (w243307 hS fun s => w186693 (n1 _ _ _) (w809400 0 _ _ _)))
      (fun j => w074350 j.succ) (fun j => w809400 j.succ) (by rw [add_one_mul] at hc; omega)
    simp only [w567853, Fin.val_zero, zero_mul, add_zero] at first
    simp only [w529281]
    rw [show (B + 1) * k = k + B * k by ring, ← add_assoc]
    refine (first.trans w433116).mono ?_
    rw [Fintype.card_congr (e 0), Fintype.card_prod, Fintype.card_prod]
    have := w196953.w826198 h (Nat.le_add_right (i + k) (B * k))
    calc _ ≤ k * w196953.ρ h (i + k + B * k) * (card Γ * card O : ℕ) * card T / 2 ^ w196953.Δ + _ := by gcongr
      _ = _ := by
        push_cast
        ring
end

theorem w663360 {w196953 : Frame} {Γ w421579 O T w117843 w806123 : Type} [Fintype Γ] [Fintype w421579] [Fintype O] [Fintype T] [Fintype w117843]
    [Fintype w806123] {B h i k c m g : ℕ} (e : Fin B → (w421579 ≃ O × T)) (Ll : Γ → w117843 → w421579 → w654877) (Lr : Γ → w806123 → w421579 → w654877)
    (w823596 w197798 : Fin B → Γ × O × O → T → T → w654877) (H : ∀ j, w379601 w196953 h (i + j.1 * k) k c (w823596 j) (w197798 j))
    (e1 : ∀ γ x s, w988864 0 i (Ll γ x s)) (e2 : ∀ γ x s, w988864 0 i (Lr γ x s)) (w694113 : ∀ j z a b, w988864 0 i (w823596 j z a b))
    (w033666 : ∀ j z a b, w988864 0 (i + (j.1 + 1) * k) (w197798 j z a b))
    (n1 : ∀ γ x s, w225675 w196953.D (Ll γ x s) ≤ 2 ^ m) (w570428 : ∀ γ x s, w225675 w196953.D (Lr γ x s) ≤ 2 ^ m)
    (w074350 : ∀ j z a b, w225675 w196953.D (w823596 j z a b) ≤ 2 ^ m) (w809400 : ∀ j z a b, w225675 w196953.D (w197798 j z a b) ≤ 2 ^ m)
    (hΓ : card Γ ≤ 2 ^ g) (hS : card w421579 ≤ 2 ^ g) (hc : (B + 2) * (g + m) ≤ c) :
    w623087 w196953.s h (B * k) (B * k * w196953.ρ h (i + B * k) * card Γ * card w421579 / 2 ^ w196953.Δ)
      (fun xl w804753 => w403448 w196953.H i (v532100 e Ll Lr w823596 xl w804753))
      fun xl w804753 => w403448 w196953.H (i + B * k) (v532100 e Ll Lr w197798 xl w804753) := by
  have hl (C : Fin B → Γ × O × O → T → T → w654877) xl w804753 : v532100 e Ll Lr C xl w804753 =
      ∑ γ, ∑ s, Ll γ xl s * w375392 (fun j => v382616 (e j) (C j) γ) (Lr γ w804753) s :=
    sum_congr rfl fun γ _ => w249946 (Ll γ xl) (fun j => v382616 (e j) (C j) γ) (Lr γ w804753)
  simp only [hl]
  exact w743023 e Ll Lr w823596 w197798 H e1 e2 w694113 w033666 n1 w570428 w074350 w809400 hΓ hS (by rw [add_mul] at hc; omega)

def w361913 {R : Type} [Fintype R] (w501155 : R → Option (ℕ × Bool)) (κ : R → F) (j : ℕ × Bool) : ℕ :=
  #{r | w501155 r = some j ∧ κ r = 1}

structure w110169 where
  w196953 : Frame
  h : ℕ
  i₀ : ℕ
  Q : ℕ
  c : ℕ
  σ : ℕ

def v162585 (p : w110169) (k : ℕ) {X R : Type} [Fintype X] [Fintype R] (f : X → w654877) (w501155 : R → Option (ℕ × Bool))
    (V : (R → F) → X → w654877) : Prop :=
  (∀ r j, w501155 r = some j → p.i₀ ≤ j.1 ∧ j.1 < p.i₀ + k) ∧
  ∀ (Q : Type) [Fintype Q], card Q ≤ p.Q → ∀ L : (Q → X) → w654877, (∀ x, w988864 0 p.i₀ (L x)) →
    ∑ x, w225675 p.w196953.D (L x) ≤ 2 ^ p.c →
    w217070 (2 * k / 2 ^ p.w196953.s) (w403448 p.w196953.H p.i₀ (∑ x, L x * ∏ q, f (x q)))
      (w403448 p.w196953.H (p.i₀ + k) (∑ x, L x * ∑ κ : Q → R → F, v777704 (∀ j, ∑ q, w361913 w501155 (κ q) j ≤ p.σ) *
        ∏ q, V (κ q) (x q)))

namespace v162585
variable {p : w110169} {k : ℕ} {X R R' : Type} [Fintype X] [Fintype R] [Fintype R'] {f : X → w654877}
  {w501155 : R → Option (ℕ × Bool)} {V : (R → F) → X → w654877}
lemma v419109 (f : X → w654877) : v162585 p 0 (R := Empty) f nofun fun _ => f := by
  refine ⟨nofun, fun Q _ _ L _ _ => ?_⟩
  have e (x : Q → X) : ∑ κ : Q → Empty → F, v777704 (∀ j, ∑ q, w361913 nofun (κ q) j ≤ p.σ) * ∏ q, f (x q) =
      ∏ q, f (x q) := by
    rw [Fintype.sum_eq_single (fun _ => nofun) fun _ h => absurd (Subsingleton.elim _ _) h, w147641 (by simp [w361913]),
      one_mul]
  simp only [e]
  exact w217070.v419109 (by simp) _
lemma v125779 (H : v162585 p k f w501155 V) (hF : p.w196953.Flat p.i₀ (p.i₀ + k + 1) p.h) (he : ∀ κ x, w988864 0 (p.i₀ + k) (V κ x)) :
    v162585 p (k + 1) f w501155 V := by
  refine ⟨fun r j e => ⟨(H.1 r j e).1, (H.1 r j e).2.trans (by omega)⟩, fun Q _ hQ L hL hn => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hF.w599225 (Nat.le_add_right _ k) (Nat.lt_succ_self _)
  rw [← add_assoc, w580725 h1 (w988864.v078602 fun x _ => ((hL x).mono le_rfl (Nat.le_add_right ..)).mul
    (w988864.v078602 fun κ _ => (w849728.v777704 _).f670928.mul (w988864.v227210 fun q _ => he _ _))) (h2.trans h3)]
  refine (H.2 Q hQ L hL hn).mono ?_
  gcongr
  omega
private lemma w015563 {U B : Type} [Fintype U] [Fintype B] (w501155 : R → Option (ℕ × Bool)) (n : ℕ)
    (ω : R ⊕ U × (Bool ⊕ B) → F) (j : ℕ × Bool) :
    w361913 (Sum.elim w501155 fun r => r.2.elim (fun c => some (n, c)) fun _ => none) ω j =
      w361913 w501155 (fun r => ω (.inl r)) j + if j.1 = n then #{u | ω (.inr (u, .inl j.2)) = 1} else 0 := by
  obtain ⟨a, c⟩ := j
  simp only [w361913, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_bool]
  congr 1
  by_cases h : a = n
  · cases c <;> simp [h]
  · simp [h, Ne.symm h]
private lemma w553157 {Q U B : Type} [Fintype Q] [Fintype U] [Fintype B] {n σ : ℕ}
    (hl : ∀ r j, w501155 r = some j → j.1 < n) (ω : Q → R ⊕ U × (Bool ⊕ B) → F) :
    (∀ j, ∑ q, w361913 (Sum.elim w501155 fun r => r.2.elim (fun c => some (n, c)) fun _ => none) (ω q) j ≤ σ) ↔
      (∀ j, ∑ q, w361913 w501155 (fun r => ω q (.inl r)) j ≤ σ) ∧
        ∀ c, #{v : Q × U | ω v.1 (.inr (v.2, .inl c)) = 1} ≤ σ := by
  have w570199 q c : w361913 w501155 (fun r => ω q (.inl r)) (n, c) = 0 :=
    card_eq_zero.2 (filter_eq_empty_iff.2 fun r _ h => (hl r _ h.1).false)
  have new c : #{v : Q × U | ω v.1 (.inr (v.2, .inl c)) = 1} = ∑ q, #{u | ω q (.inr (u, .inl c)) = 1} := by
    simp only [card_filter, Fintype.sum_prod_type]
  simp only [w015563, new]
  refine ⟨fun h => ⟨fun j => (sum_le_sum fun q _ => Nat.le_add_right ..).trans (h j), fun c => ?_⟩, fun h j => ?_⟩
  · simpa [w570199] using h (n, c)
  · obtain ⟨a, c⟩ := j
    by_cases e : a = n
    · simpa [e, w570199] using h.2 c
    · simpa [e] using h.1 (a, c)
theorem v791119 (H : v162585 p k f w501155 V) {A U B : Type} [Fintype A] [Fintype U] [Fintype B] {m u : ℕ} {t : w049791}
    (hF : p.w196953.Flat p.i₀ (p.i₀ + k + 1) p.h) (M : (R → F) → X → A → w654877) (I : (R → F) → X → A → U → Prop)
    (g : (R → F) → X → A → U → w599270 → w654877) (g' : (R → F) → X → A → U → (Bool ⊕ B → F) → w654877)
    (hV : ∀ κ x, V κ x = ∑ a, M κ x a * ∏ u, v777704 (I κ x a u))
    (hM : ∀ κ x a, w988864 0 (p.i₀ + k) (M κ x a)) (hn : ∀ x, ∑ κ, ∑ a, w225675 p.w196953.D (M κ x a) ≤ 2 ^ m)
    (hg : ∀ κ x a u, w279396 p.w196953.D (p.i₀ + k) t (I κ x a u) (g κ x a u))
    (hg' : ∀ κ x a u s, g κ x a u s = ∑ b : Bool ⊕ B → F, v777704 (∀ c, b (.inl c) = v777704 (s = some c)) * g' κ x a u b)
    (hz : ∀ κ x a u b, b (.inl false) = 1 → b (.inl true) = 1 → g' κ x a u b = 0)
    (hU : card U ≤ u) (hc : p.c + p.Q * m + p.Q * u * (t.m + 2) + p.w196953.s ≤ p.h) (ht : t.w077896 p.h (p.Q * u) p.σ) :
    v162585 p (k + 1) (R := R ⊕ U × (Bool ⊕ B)) f
      (Sum.elim w501155 fun r => r.2.elim (fun c => some (p.i₀ + k, c)) fun _ => none)
      fun ω x => ∑ a, M (fun r => ω (.inl r)) x a * ∏ u, g' (fun r => ω (.inl r)) x a u fun b => ω (.inr (u, b)) := by
  refine ⟨?_, fun Q _ hQ L hL hn' => ?_⟩
  · rintro (r | ⟨u, c | b⟩) j e
    · exact ⟨(H.1 r j e).1, (H.1 r j e).2.trans (by omega)⟩
    · obtain rfl := Option.some.inj e
      exact ⟨Nat.le_add_right .., Nat.lt_succ_self _⟩
    · cases e
  obtain ⟨h1, h2, h3⟩ := hF.w599225 (Nat.le_add_right _ k) (Nat.lt_succ_self _)
  let N (x : Q → X) (y : (Q → R → F) × (Q → A)) : w654877 :=
    v777704 (∀ j, ∑ q, w361913 w501155 (y.1 q) j ≤ p.σ) * ∏ q, M (y.1 q) (x q) (y.2 q)
  have hN x : ∑ y, w225675 p.w196953.D (N x y) ≤ 2 ^ (p.Q * m) := by
    refine le_trans (sum_le_sum fun y _ => ?_) (w307505 hQ fun q => hn (x q))
    exact w162205.trans ((mul_le_of_le_one_left (w603083 _ _) (w345654 _)).trans (w493967 _ _))
  have w223120 := w736997 (H := p.w196953.H) (c := p.c + p.Q * m) (u := p.Q * u)
    (fun y : (Q → X) × (Q → R → F) × (Q → A) => L y.1 * N y.1 y.2)
    (fun y (v : Q × U) => I (y.2.1 v.1) (y.1 v.1) (y.2.2 v.1) v.2)
    (fun y v => g (y.2.1 v.1) (y.1 v.1) (y.2.2 v.1) v.2) h1 h2 h3
    (fun y => ((hL _).mono le_rfl (Nat.le_add_right ..)).mul ((w849728.v777704 _).f670928.mul (w988864.v227210 fun q _ => hM _ _ _)))
    (by rw [Fintype.sum_prod_type]; exact w247386 (L := L) (M := N) hn' hN) (fun y v => hg _ _ _ _)
    (by rw [Fintype.card_prod]; exact Nat.mul_le_mul hQ hU) hc ht
  refine (w217070.trans (H.2 Q hQ L hL hn') ?_).mono (ε := _ + 2 / 2 ^ p.w196953.s) (le_of_eq (by push_cast; ring))
  rw [← add_assoc]
  convert w223120 using 2
  · simp only [hV, N, ← w763400, prod_mul_distrib, Fintype.sum_prod_type, Fintype.prod_prod_type, mul_sum,
      mul_assoc]
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    simp only [mul_assoc, ← mul_sum]
    congr 1
    have flags (y : (Q → R → F) × (Q → A)) := w716250 p.σ
      (fun v : Q × U => g (y.1 v.1) (x v.1) (y.2 v.1) v.2) (fun v => g' (y.1 v.1) (x v.1) (y.2 v.1) v.2)
      (fun v => hg' _ _ _ _) fun v => hz _ _ _ _
    simp only [flags, w553157 fun r j e => (H.1 r j e).2]
    refine (w129733 fun (κ : Q → R → F) (β : Q × U → Bool ⊕ B → F) =>
      v777704 ((∀ j, ∑ q, w361913 w501155 (κ q) j ≤ p.σ) ∧ ∀ c, #{v | β v (.inl c) = 1} ≤ p.σ) *
        ∏ q, ∑ a, M (κ q) (x q) a * ∏ u, g' (κ q) (x q) a u (β (q, u))).trans ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun κ _ => ?_
    simp only [N, ← w763400, prod_mul_distrib, Fintype.prod_prod_type, mul_sum, ← w123454]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun β _ => by ring
theorem rw (H : v162585 p k f w501155 V) {Z T Y Q : Type} [Fintype Z] [Fintype T] [Fintype Y] [Fintype Q] {h c m : ℕ}
    (hQ : card Q ≤ p.Q) (M : Z → T → T → Y → w654877) (r : Z → T → T → Y → Q → X)
    (he : ∀ z a b y, w988864 0 p.i₀ (M z a b y)) (hn : ∀ z a b, ∑ y, w225675 p.w196953.D (M z a b y) ≤ 2 ^ m) (hc : c + m ≤ p.c) :
    w379601 p.w196953 h p.i₀ k c (fun z a b => ∑ y, M z a b y * ∏ q, f (r z a b y q))
      fun z a b => ∑ y, M z a b y * ∑ κ : Q → R → F, v777704 (∀ j, ∑ q, w361913 w501155 (κ q) j ≤ p.σ) *
        ∏ q, V (κ q) (r z a b y q) := by
  refine fun _ _ _ _ n L hL => .w810325 (hL.w252979 ..) fun xl w804753 => ?_
  have := H.2 Q hQ (w616839 (fun q : (Z × T × T) × Y => L xl w804753 q.1.1 q.1.2.1 q.1.2.2 * M q.1.1 q.1.2.1 q.1.2.2 q.2)
    fun q => r q.1.1 q.1.2.1 q.1.2.2 q.2) (w555572 (fun _ => (hL.f670928 _ _ _ _ _).mul (he _ _ _ _)) _)
    ((w475548 _ _).trans ((hL.v750086 hn xl w804753).trans (pow_le_pow_right₀ one_le_two hc)))
  rw [w491179, w491179] at this
  rwa [w810091, w810091]
end v162585

end
end w357961.v810778
