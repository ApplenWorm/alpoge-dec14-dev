module
public import P.M62184
public import P.M02071
public import P.M03307
public import P.M08033

@[expose] public section

namespace w439130.w966260.v534810
open w439130.w966260.Core w439130.w966260.v542217 w439130.w966260.w279396 w439130.w966260.w249689 w439130.w966260.w249689.w630761

def w884276 (g : ℕ) : ℕ := 2 * g * g + 1
def w550668 (g : ℕ) : ℕ := g * (g * ((2 * g + g * g + 1) * w884276 g) + 1)
def w443803 (w012955 : ℕ → ℕ → ℕ) (g : ℕ) : ℕ := w012955 (g * g) ((w550668 g + w884276 g) * g)
def w942959 (g : ℕ) : ℕ := w553117 g g (w884276 g) (w550668 g) + w771857 g g (w884276 g) (w550668 g)
def v258190 (κ g : ℕ) : ℕ := w450973 g g (w884276 g) (w550668 g) + w692957 g g (w884276 g) (w550668 g) +
  w500834 g g (w884276 g) (w550668 g) + g * w942959 g + κ
def w443330 (κ g m : ℕ) : ℕ :=
  w042063 g κ (w942959 g) (v258190 κ g) (m + 1) (w248361 ((κ + 1) ^ g)) (w550668 g) +
    v088870 ((κ + 1) ^ g) (m + 1) + 3 * ((κ + 1) ^ g * (κ + 1) ^ g) + g * g + g + 3
def w978928 (w012955 : ℕ → ℕ → ℕ) (g m : ℕ) : ℕ := 4 * w443330 (w443803 w012955 g) g m ^ 2

theorem w121881 {ι : Type} {k Q Q' : ℕ} {J : ℝ} {F : MvPolynomial ι ℤ} (hQ : Q ≤ Q') (h : v665907 k Q' J F) : v665907 k Q J F :=
  ⟨h.1, fun a => (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (w271247.w796135 _)).trans (h.2 a)⟩

theorem w550418 (hRE : w024467) (w886503 : w017432) (w862524 : w197960) (hSC : w841411)
    (w203611 : w493294) (w775492 : v176865) (hT : v483322) (hSM : w528128) (h3 : w737394) (w395051 : w164863)
    (w886819 : w579639) (w497603 : w956705) {w012955 : ℕ → ℕ → ℕ}
    (hE : ∀ S N S' N', S ≤ S' → N ≤ N' → w727626 S N (w012955 S' N')) : w059584 (w443803 w012955) (w978928 w012955) := by
  classical
  intro B hB α β σ φ _ _ _ _ _ n k g m hn hk hg
  have w571971 : n ≤ g := by omega
  have w835748 : k ≤ g := by omega
  have sg : Fintype.card σ ≤ g := by omega
  have w079319 : w110723 (Fintype.card σ) n ≤ w884276 g := by
    have : n - 1 ≤ g := by omega
    unfold w110723 w884276
    gcongr
  generalize hθ : w110723 (Fintype.card σ) n = θ at w079319
  have w412269 : k * (k * ((2 * k + n * k + 1) * θ) + 1) ≤ w550668 g := by
    unfold w550668
    gcongr
  have hA := w303338 hRE w886503 w862524 hSC w203611 w775492 hT (Fintype.card σ) n k (k * (k * ((2 * k + n * k + 1) * θ) + 1))
    (w443803 w012955 g) hn (hE _ _ _ _ (Nat.mul_le_mul sg (by omega)) (by rw [hθ]; gcongr))
  rw [hθ] at hA
  simp only [w978928]
  generalize w443803 w012955 g = κ at hA ⊢
  have := w405081 σ κ
  let : Fintype (w331980 σ κ) := Fintype.ofFinite _
  have w335936 : Fintype.card (w331980 σ κ) ≤ (κ + 1) ^ g := (w309020 σ κ).trans (Nat.pow_le_pow_right κ.succ_pos sg)
  have w375061 := Nat.mul_le_mul w335936 w335936
  have cM' := w335936.trans (Nat.le_mul_self _)
  have w724054 := Nat.mul_le_mul w835748 (by omega : Fintype.card α ≤ g)
  obtain ⟨w730600, w633647⟩ : ∃ w730600, w730600 = w443330 κ g m := ⟨_, rfl⟩
  rw [← w633647]
  rw [w443330] at w633647
  have sq : 2 * w730600 ≤ 4 * w730600 ^ 2 := by nlinarith
  have hC := hB (w620892 α β σ κ) (w287700 β σ κ) (Option φ) n 3 (4 * w730600 ^ 2)
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega)
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega)
    (by rw [Fintype.card_option]; omega) hn (by omega) (by omega)
  have hM := w619057 hT h3 w395051 w886819 w497603 α β σ φ n k _ κ _ _ (m + 1) _ _ w730600 _ _ hn hk m.succ_pos hA
    (w791828 hSM σ κ (m + 1) k _ m.succ_pos w335936) (w734837 (by omega) hC) (by
      generalize k * (k * ((2 * k + n * k + 1) * θ) + 1) = a at w412269
      have eg : w553117 n k θ a + w771857 n k θ a ≤ w942959 g := by
        unfold w942959 w553117 w771857
        gcongr
      generalize w553117 n k θ a + w771857 n k θ a = E at eg
      have dg : w450973 n k θ a + w692957 n k θ a + w500834 n k θ a + k * E + κ ≤ v258190 κ g := by
        unfold v258190 w450973 w692957 w500834
        gcongr
      refine le_trans ?_ (show w042063 g κ (w942959 g) (v258190 κ g) (m + 1) (w248361 ((κ + 1) ^ g)) (w550668 g) ≤ w730600
        by omega)
      unfold w042063
      gcongr)
  generalize B (4 * w730600 ^ 2) = T at hM ⊢
  have w641148 : T * 5 ≤ T * (4 * w730600 ^ 2) := Nat.mul_le_mul_left T (by omega)
  have hQ : 2 * T + 1 ≤ (T + 1) * (4 * w730600 ^ 2) := by rw [add_mul]; omega
  intro J z den num e u τ γ M h1 h2 h4 h5 w911673 h7 w376869 w004267 w754179 w206190 h12 h13 w428469 w147580
  obtain ⟨H, H0, w391041, w357067, w891873⟩ := hM J z den num e u τ γ M (le_trans (Nat.cast_le.2 (by rw [add_mul]; omega)) h1) h2 h4
    (w121881 hQ h5) (fun l => w121881 hQ (w911673 l)) h7 w376869 w004267 w754179 w206190 h12 h13 w428469 w147580
  exact ⟨H, H0, w391041, w121881 m.le_succ w357067, w891873⟩

def w778976 (g : ℕ) : ℕ := w492142 g g (w047437.bound g g g) g g g g
def w150123 (g : ℕ) : ℕ := w778976 g * (g + 3) + 2 * g * g ^ 2 + (g + 1) * g + 8 * g + 4

theorem w896704 (hT : v483322) (w004937 : w270373) (w725063 : w409182) (w214884 : w851483) (hCD : w008488) (w021930 : w710782)
    (hPR : w407161) (w221249 : w956705) : w132650 w150123 := by
  classical
  intro w927159 w668957 hM σ ν ζ φ _ _ _ _ n k g m hn hk hg
  have w571971 : n ≤ g := by omega
  have w835748 : k ≤ g := by omega
  have c1 : Fintype.card σ ≤ g := by omega
  have c2 : Fintype.card ν ≤ g := by omega
  have w915672 : Fintype.card ζ ≤ g := by omega
  have w905775 : Fintype.card φ ≤ g := by omega
  have pos : 0 < w778976 g := Nat.succ_pos _
  have p1 : (Fintype.card φ + 1) * Fintype.card ζ ≤ (g + 1) * g := by gcongr
  have p2 : 2 * n * k ^ 2 ≤ 2 * g * g ^ 2 := by gcongr
  have w042049 : w778976 g * (Fintype.card σ + Fintype.card ν + Fintype.card ζ + Fintype.card φ + 2) + w778976 g ≤
      w778976 g * (g + 3) := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  have hP := w004937 w725063 w214884 hCD w021930 hPR w221249 σ ν ζ φ n k _ (w778976 g) _ m _ _ hn hk
    (fun _ _ D b bi Q₀ R => w047437.w895743 hT w725063 hn hk D b bi Q₀ R)
    (hM (v810589 σ ν φ) (w153461 ζ φ) (Option σ) φ n (w778976 g) (w150123 g) m hn pos (by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option, w150123]
      omega))
    (by
      unfold w778976 w492142 w047437.bound
      gcongr)
  simp only [w509768, Function.comp]
  generalize w668957 (w150123 g) m = T at hP ⊢
  obtain ⟨S, hS⟩ : ∃ S, S = w150123 g := ⟨_, rfl⟩
  rw [← hS] at hP ⊢
  rw [w150123] at hS
  have w641148 : T * 4 ≤ T * S := Nat.mul_le_mul_left T (by omega)
  have hQ : 3 * T + 2 * n * k ^ 2 + 1 ≤ (T + 1) * S := by rw [add_mul]; omega
  intro J t D b bi cls M h1 h2 h3 h4 h5 w911673 h7 w376869
  exact hP J t D b bi cls M (le_trans (Nat.cast_le.2 (by rw [add_mul]; omega)) h1) h2 (w121881 hQ h3)
    (fun f w => w121881 hQ (h4 f w)) h5 w911673 h7 fun w =>
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (Real.log_nonneg (le_max_left _ _))).trans (w376869 w)

end w439130.w966260.v534810
