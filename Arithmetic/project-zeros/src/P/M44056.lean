module
public import P.M76981
public import P.M36468

@[expose] public section

namespace w357961.v810778.w545467
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Fintype (card)
noncomputable section
variable {𝓛 : w412838}

lemma w927975 : card 𝓛.w421579 = 2 ^ (card 𝓛.w376745 * 2 ^ 𝓛.l * 2 ^ 𝓛.T) := by
  simp [w412838.w421579, pow_mul]

lemma w911398 : card 𝓛.w141995 = 2 ^ ((𝓛.k₀ + card 𝓛.w836223 * 2 ^ (𝓛.l + 1)) * 2 ^ 𝓛.T) := by
  simp [w412838.w141995, pow_mul]

lemma w060291 {D w383109 : ℕ} {E : (𝓛.w102026 → F) → w654877} (hE : ∀ z, w225675 D (E z) ≤ 2 ^ w383109) (x : v188849 𝓛.T → 𝓛.w775528 → F) :
    w225675 D (𝓛.v382616 (w174206 E) x) ≤ 2 ^ (card 𝓛.w464435 * (card 𝓛.w812906 * 2 ^ (𝓛.l + 1) + w383109) * 2 ^ 𝓛.T) := by
  have hB : card (v188849 𝓛.T) = 2 ^ 𝓛.T := by simp
  have e : card 𝓛.w464435 * (card 𝓛.w812906 * 2 ^ (𝓛.l + 1) + w383109) * 2 ^ 𝓛.T =
      card 𝓛.w464435 * card 𝓛.w812906 * 2 ^ (𝓛.l + 1) * 2 ^ 𝓛.T + card (v188849 𝓛.T) * (card 𝓛.w464435 * w383109) := by
    rw [hB]; ring
  rw [e]
  unfold w412838.v382616
  refine w480762 (by simp [pow_mul]) fun sl => ?_
  rw [← mul_assoc, mul_comm]
  unfold w174206
  refine w917396 (w156575 fun g => w156575 fun j => hE _) ((w849728.v777704 _).mul ?_)
  unfold w362597 w682678
  exact w849728.v777704 _

lemma w657803 {i : ℕ} {E : (𝓛.w102026 → F) → w654877} (hE : ∀ z, w988864 0 i (E z)) (x : v188849 𝓛.T → 𝓛.w775528 → F) :
    w988864 0 i (𝓛.v382616 (w174206 E) x) := by
  refine w988864.v078602 fun sl _ => (w849728.v777704 _).f670928.mul ((w849728.v777704 _).f670928.mul ?_)
  exact w988864.v227210 fun g _ => w988864.v227210 fun j _ => hE _

abbrev v174840 (𝓛 : w412838) :=
  Fin (𝓛.H + 1) → (v188849 𝓛.T → 𝓛.w775528 → F) → (v188849 𝓛.T → 𝓛.w609625 → F) → (v188849 𝓛.T → 𝓛.w609625 → F) → w654877

variable {x : ℕ} (P : v853187 𝓛 x) (w : v188849 𝓛.T × Fin 𝓛.w342685 → w689164 (𝓛.l + 1)) (h : ℕ)

def w242146 (γ : 𝓛.w141995) (x s : 𝓛.w421579) : w654877 := v317341 h * (v777704 (P.good fun g k => γ g (.inl k)) *
  ((P.w758493 fun g k => γ g (.inl k)).w887237 γ w * (P.w758493 fun g k => γ g (.inl k)).w615379 0 γ x s))
def w756786 (γ : 𝓛.w141995) (x s : 𝓛.w421579) : w654877 := (P.w758493 fun g k => γ g (.inl k)).w615379 1 γ x s

lemma w326859 (w823596 : v174840 𝓛) (xl w804753 : 𝓛.w421579) : v317341 h * P.v489398 w w823596 xl w804753 =
    v532100 𝓛.w919249 (w242146 P w h) (w756786 P) (fun c z => w823596 c ((P.w758493 fun g k => z.1 g (.inl k)).w321856 c z)) xl w804753 :=
  w935827 _ _ _ _

lemma w482563 (γ : 𝓛.w141995) (x s : 𝓛.w421579) : w849728 (w756786 P γ x s) := w849728.v777704 _

lemma w225933 {i : ℕ} (hi : 1 ≤ i) (γ : 𝓛.w141995) (x s : 𝓛.w421579) : w988864 0 i (w242146 P w h γ x s) :=
  ((w185803 h).mono le_rfl hi).mul ((w849728.v777704 _).mul ((w849728.v777704 _).mul (w849728.v777704 _))).f670928

lemma w290087 {D m : ℕ} (hD : 0 < D) (hm : h / D + 1 ≤ m) (γ : 𝓛.w141995) (x s : 𝓛.w421579) :
    w225675 D (w242146 P w h γ x s) ≤ 2 ^ m :=
  w713432 (w917396 (w095301 hD h) ((w849728.v777704 _).mul ((w849728.v777704 _).mul (w849728.v777704 _)))) hm

variable {w196953 : Frame} {i k c m g r : ℕ} {w823596 w197798 : v174840 𝓛}

lemma w222753 (H : ∀ j, w379601 w196953 h (i + j.1 * k) k c (w823596 j) (w197798 j)) (hi : 1 ≤ i) (hr : i + (𝓛.H + 1) * k ≤ r)
    (e : ∀ j z a b, w988864 0 i (w823596 j z a b)) (e' : ∀ j z a b, w988864 0 (i + j.1 * k + k) (w197798 j z a b))
    (n : ∀ j z a b, w225675 w196953.D (w823596 j z a b) ≤ 2 ^ m) (n' : ∀ j z a b, w225675 w196953.D (w197798 j z a b) ≤ 2 ^ m)
    (hm : h / w196953.D + 1 ≤ m) (hΓ : card 𝓛.w141995 ≤ 2 ^ g) (hS : card 𝓛.w421579 ≤ 2 ^ g) (hc : (𝓛.H + 3) * (g + m) ≤ c) :
    w623087 w196953.s h ((𝓛.H + 1) * k) (((𝓛.H + 1) * k : ℕ) * (w196953.ρ h r * card 𝓛.w141995 * card 𝓛.w421579 / 2 ^ w196953.Δ))
      (fun xl w804753 => w403448 w196953.H i (v317341 h * P.v489398 w w823596 xl w804753))
      fun xl w804753 => w403448 w196953.H (i + (𝓛.H + 1) * k) (v317341 h * P.v489398 w w197798 xl w804753) := by
  have L := w663360 (w196953 := w196953) (h := h) (i := i) (k := k) (c := c) (m := m) (g := g) (Γ := 𝓛.w141995) (w117843 := 𝓛.w421579)
    (w806123 := 𝓛.w421579) 𝓛.w919249 (w242146 P w h) (w756786 P)
    (fun j (z : 𝓛.w141995 × 𝓛.w585698 × 𝓛.w585698) => w823596 j ((P.w758493 fun g' k' => z.1 g' (.inl k')).w321856 j z))
    (fun j (z : 𝓛.w141995 × 𝓛.w585698 × 𝓛.w585698) => w197798 j ((P.w758493 fun g' k' => z.1 g' (.inl k')).w321856 j z))
    (fun j => w628425 (Z' := 𝓛.w141995 × 𝓛.w585698 × 𝓛.w585698) (H j) fun z => (P.w758493 fun g' k' => z.1 g' (.inl k')).w321856 j z)
    (w225933 P w h hi) (fun γ x s => (w482563 P γ x s).f670928) (fun j z a b => e j _ a b)
    (fun j z a b => by rw [show i + (j.1 + 1) * k = i + j.1 * k + k by ring]; exact e' j _ a b)
    (w290087 P w h w196953.w975546 hm) (fun γ x s => w383682 (w482563 P γ x s))
    (fun j z a b => n j _ a b) (fun j z a b => n' j _ a b) hΓ hS (le_trans (le_of_eq (by ring)) hc)
  refine (L.congr (fun xl w804753 => by rw [w326859]) fun xl w804753 => by rw [w326859]).mono ?_
  have hρ := w423101 w196953 h (show i + (𝓛.H + 1) * k ≤ r from hr)
  rw [mul_div_assoc']
  push_cast
  simp only [mul_assoc]
  gcongr

lemma w134147 (hi : 1 ≤ i) (e : ∀ j z a b, w988864 0 i (w823596 j z a b)) (n : ∀ j z a b, w225675 w196953.D (w823596 j z a b) ≤ 2 ^ m)
    (hm : h / w196953.D + 1 ≤ m) (hΓ : card 𝓛.w141995 ≤ 2 ^ g) (hS : card 𝓛.w421579 ≤ 2 ^ g)
    (hc : (𝓛.H + 3) * (g + m) + w196953.s ≤ w196953.H i) (xl w804753 : 𝓛.w421579) :
    w217070 (1 / 2 ^ w196953.s) (w403448 w196953.H i (v317341 h * P.v489398 w w823596 xl w804753))
      (w403448 w196953.H (i + 1) (v317341 h * P.v489398 w w823596 xl w804753)) := by
  rw [w326859]
  have ce : ∀ (j : Fin (𝓛.H + 1)) (z : 𝓛.w141995 × 𝓛.w585698 × 𝓛.w585698) a b,
      w988864 0 (i + 1) (w823596 j ((P.w758493 fun g' k' => z.1 g' (.inl k')).w321856 j z) a b) :=
    fun j z a b => (e j _ a b).mono le_rfl (by omega)
  have cn : ∀ (j : Fin (𝓛.H + 1)) (z : 𝓛.w141995 × 𝓛.w585698 × 𝓛.w585698) a b,
      w225675 w196953.D (w823596 j ((P.w758493 fun g' k' => z.1 g' (.inl k')).w321856 j z) a b) ≤ 2 ^ m :=
    fun j z a b => n j _ a b
  exact trunc (w296188 𝓛.w919249 (w225933 P w h (by omega)) (fun γ x s => (w482563 P γ x s).f670928) ce _ _)
    (w144410 𝓛.w919249 (w290087 P w h w196953.w975546 hm) (fun γ x s => w383682 (w482563 P γ x s))
      cn hΓ hS _ _) (le_trans (le_of_eq (by ring)) hc)

end
end w357961.v810778.w545467
