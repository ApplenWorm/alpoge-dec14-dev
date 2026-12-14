import P.M67705
import P.M96034
import P.M43231
import P.M56978
import P.M13230
import P.M92240
import P.M18003
import P.M07410
import P.M40343
import P.M65367
import P.M81580
import P.M99057
import P.M35500
import P.M43649

open scoped NNReal BigOperators
noncomputable section
namespace w403962.w895625
open w439130 w439130.w949381 v823908
open w357961 w357961.w560388.w846893 MvPolynomial w873140 w439130.E
open w357961.w560388 (w689164)
open w357961.w080701 (w702044)

section
variable [v074912] {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {e : ℝ}

theorem w204209 (hk : 1 ≤ k) {a : ℝ} (ha : a ≤ w004386 k s) (x : w095908 ι φ s k)
    (i : Fin s)
    (P : w689164 (w667447 (w988133 ι κ φ s) (v819083 ι s (v823908.w300870 ι n s k))))
    (hP : P.v783589 (w714560 a)) : ((w055378 κ n x i P).K (.inl ())).v783589 (w714560 a) := by
  have h0 := v820039.w290012 (s := s) hk
  have two : a ≤ 2 * w004386 k s := by linarith
  refine (w689164.w103885 ..).2 ⟨trivial, fun w hw => ?_⟩
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hw
  obtain ⟨f₀, -, rfl⟩ := List.mem_map.1 hf
  refine ⟨⟨⟨hP, ?_⟩, ha⟩, ha.trans (le_add_of_nonneg_left (le_max_left _ _))⟩
  unfold w140159
  refine (w689164.w103885 ..).2 ⟨two, fun w hw => ?_⟩
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
  exact two

theorem w227023 (hk : 1 ≤ k) {a : ℝ} (ha : a ≤ w004386 k s)
    (x : w095908 ι φ s k) :
    ∀ j : ℕ, (w661823 κ n x j).v783589 (w714560 a)
  | 0 => ha
  | j + 1 => by
    rw [v820039.w050294]
    split_ifs with h
    · exact ⟨w227023 hk ha x j, w204209 hk ha x ⟨j, h⟩ _
          (w227023 hk ha x j)⟩
    · exact w227023 hk ha x j

theorem w745599 (hk : 1 ≤ k) (he : 0 ≤ e) (w938749 : (2 * s + 8) * e ≤ w004386 k s)
    (x : w095908 ι φ s k) :
    w522312 (w462499 ι κ φ n s k x) (w940986 e) e := by
  intro r hr
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  have two : 2 * e ≤ w004386 k s := le_trans (mul_le_mul_of_nonneg_right
      (by linarith [Nat.cast_nonneg (α := ℝ) s]) he) w938749
  obtain ⟨h₁, h₂⟩ := w013305 (ι := ι) (B := v823908.w300870 ι n s k) he i
  have one : (1 : ℝ) ≤ v074912.sz k := by
    exact_mod_cast (show 1 ≤ v074912.sz k by have := v074912.w641148 k; omega)
  exact ⟨le_trans (by linarith) h₁, h₂.trans (le_trans
      (by linarith [v820039.w057522 (s := s) hk]) one), two,
    w204209 hk two x i _ (w227023 hk two x i)⟩

theorem w941036 (span : w600693) (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k)
    (hn : 0 < n) (hnk : n ≤ k) (hL : w949130 ι κ φ n s k) {p : ℕ} [Fact p.Prime] {z : ι → ℤ}
    {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {N : ℝ} {y' : v819083 ι s (v823908.w300870 ι n s k) →
        w988133 ι κ φ s → ℤ}
    {len : w689164 (w667447 (w988133 ι κ φ s) (v819083 ι s (v823908.w300870 ι n s k))) →
        w689164 (w667447 (w988133 ι κ φ s) (v819083 ι s (v823908.w300870 ι n s k))) → ℝ}
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c))
    (hu : ∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k)
    (hp : v074912.sz k < p) (hN : (v074912.sz k : ℝ) ≤ N) (w360284 : N ^ 3 ≤ p)
    (hy : w797570 p n y' (w193424 (s := s) (k := k) n z ρ u))
    (he : 0 ≤ e) (w938749 : (2 * s + 8) * e ≤ w004386 k s)
    (w396452 : (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / w004386 k s) ≤ v074912.sz k)
    (w727006 : w877795 p (w651953 ι κ φ n s) N e (v074912.sz k) y' len) {x : w095908 ι φ s k}
    {dp : v819083 ι s (v823908.w300870 ι n s k) → w988133 ι κ φ s → ℝ} {dq : Fin s → φ → ℝ}
    (w350140 : ∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f)
    (w328243 : w706972 x dq)
    (hR : w903476 (w462499 ι κ φ n s k x) (w940986 e) len dp (2 * e) (1 / (v074912.sz k : ℕ)))
    {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} (w604799 : w778776 x g τ γ) :
        w071004 n s k p z ρ u g τ γ := by
  intro F hF
  by_contra w713276
  obtain ⟨i, hi, G, hG, w736210⟩ := w265788 p _ τ γ _ _ s F hF w713276
  have hk : 1 ≤ k := hn.trans_le hnk
  have w595136 : 0 < N :=
      lt_of_lt_of_le (by exact_mod_cast (show 0 < v074912.sz k by have := v074912.w641148 k; omega)) hN
  have three : 3 * e ≤ w004386 k s :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) s]) he) w938749
  let i' : Fin s := ⟨i, hi⟩
  have w920414 := w430903 w265110 w368728 w373627
      w983209
      w749011 w366803 ι κ φ n s k hι hκ hφ hn hnk hL z ρ u g τ γ x p N y' w604799
    (fun c => (hρ c).1) hu hp hN w360284 hy i' (fun _ => G) (fun _ => hG)
  have w000881 : ev (w702044 p) (w651953 ι κ φ n s) (w664217 p (w702044 p) (y' (.inr (.inl i'))))
      (∏ _a : Fin (w001238 k s (i' + 1) N), w928214 (κ := κ) (φ := φ) (s := s) p n G)
          ≠ 0 := by
    rw [map_prod]
    simp only [w500816 p (y' (.inr (.inl i'))) z (fun m => hy (.inr (.inl i')) (.inl m)) G]
    rw [Finset.prod_const]
    exact pow_ne_zero _ w736210
  obtain ⟨-, ok, short, -⟩ := w300987.w303583 _
      ((w260817 ι κ φ n s k hι hκ hφ hn hnk hL).2 x) _ le_rfl _
    (List.mem_map.2 ⟨i', List.mem_finRange i', rfl⟩)
  have low := w727006.lower (.inr (.inl i')) (w692926 κ i') _ (w988748 κ n x i') _
      ⟨_, v820039.w053879 i'⟩
    (w013305 (ι := ι) (B := v823908.w300870 ι n s k) he i').1 ok short w000881 fun R
        hR => w920414 R
      (w938735 p _ (w692926 (ι := ι) (φ := φ) κ i') w595136.le
          (three.trans (w285062 hL.pos _)) hR).1
      (w938735 p _ (w692926 (ι := ι) (φ := φ) κ i') w595136.le
          (three.trans (w047804 k s _)) hR).2
  exact low.not_gt (w073883 span hL hk hn hρ hu hp w595136 hy he w938749 w396452 w727006 w350140 w328243 hR i')

theorem w461425 (span : w600693) {J₀ J₁ Q : ℕ} (h₀ : J₀ ≤ J₁)
    (h₁ : (Q + 1) * v074912.sz k ≤ J₁) (hι : Fintype.card ι ≤ k)
    (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hL : w949130 ι κ φ n s k) (he : 0 ≤ e)
    (w938749 : (2 * s + 8) * e ≤ w004386 k s) (w396452 :
        (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / w004386 k s) ≤ v074912.sz k)
    (hF : ∀ x : w095908 ι φ s k, (w462499 ι κ φ n s k x).v855993 →
        (∀ l, (w462499 ι κ φ n s k x).τ l ≤ 1) →
      w522312 (w462499 ι κ φ n s k x) (w940986 e) e →
          w123803 (w462499 ι κ φ n s k x) (w940986 e) e J₀ Q) :
    w157367 ι κ φ n s k J₁ ((Q + 1) * v074912.sz k) := by
  intro J pl w g τ γ M hJ₁ hτ w618899 hM w354958
  have w632629 : (J₀ : ℝ) ≤ J := (Nat.cast_le.2 h₀).trans hJ₁
  have w513829 : (((Q + 1) * v074912.sz k : ℕ) : ℝ) ≤ J := (Nat.cast_le.2 h₁).trans hJ₁
  have hs := hL.le
  have w578897 : 1 ≤ k := le_trans hn hnk
  obtain ⟨hk, hwf⟩ := w260817 ι κ φ n s k hι hκ hφ hn hnk hL
  have w786317 : 1 ≤ v074912.sz k := le_trans w578897 hk.le
  have w281186 : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) w786317) w513829
  obtain ⟨x, hA, hG, -⟩ := w328886 ι φ s k hι hφ w578897 hs g τ γ
      (fun j f => v023688 (w j f) / J) hτ
    (fun j hj => ⟨fun f => ⟨((w618899 j hj).1 f).1,
        div_nonneg (Real.log_nonneg (le_max_left _ _)) w281186.le, by
      rw [div_le_iff₀ w281186]; linarith [((w618899 j hj).1 f).2.2.2]⟩, (w618899 j hj).2.2.1,
          (w618899 j hj).2.2.2⟩)
  have hM' : v023688 M ≤ ((w462499 ι κ φ n s k x).k : ℝ) * J :=
    w354958.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) w281186.le)
  obtain ⟨q, hq, w780477, w423175, w264725⟩ := hF x (hwf x) (w084428 ι κ φ n s k x w578897)
      (w745599 w578897 he w938749 x) J w632629 M hM hM'
  refine ⟨q, hq, w780477, w423175, ?_⟩
  intro y ex ρ w446436 hρ w294486
  obtain ⟨p, hp, N, w062196, hkp, w844260, w360284, w927163⟩ := w264725 _ _
    (w174344 w350560 ι κ φ n s k hι hκ hφ hn hnk hL Q J pl w g τ γ M q y ex
        ρ x w513829 hτ
      (fun j hj => ⟨(w618899 j hj).1, (w618899 j hj).2.1⟩) w780477 w446436 (fun i => (hρ i).1) w294486 hA)
  refine ⟨p, hp, w062196, lt_trans hk hkp, ?_⟩
  intro z hz
  have hpq : ¬ (p : ℤ) ∣ q := fun h => w062196 (Dvd.dvd.mul_right h M)
  obtain ⟨hrep, w157548⟩ := w980814.w602794 ι κ φ n s k pl w y ex ρ q p z
    hp.out hpq (fun i => (hρ i).2) w294486 hz
  obtain ⟨len, w727006, rules⟩ := w927163 _ hrep
  exact w941036 span hι hκ hφ hn hnk hL (fun c => ⟨(hρ c).1.1, w157548 c⟩)
    (fun j _ f => by rw [totalDegree_X]; exact w578897) hkp w844260 w360284
        (fun _ _ => Int.ModEq.refl _) he w938749 w396452 w727006
    (dq := fun i f => v023688 (w i f) / J) (fun _ _ => rfl) hG rules hA

end

theorem w250139 {k s : ℕ} (hk : 1 ≤ k) (hs : s ≤ k) : (2 * s + 8) * (1 / (w673512 s k : ℝ)) ≤
    w004386 k s := by
  have q := w406357 k
  have h₁ : (2 * s + 8) * 15 ≤ (2 * k + 2) ^ 2 * (2 * k + 2) ^ 4 :=
      Nat.mul_le_mul (by nlinarith) (by omega)
  have h₂ : 4 * (k ^ 2 + k) ≤ (2 * k + 2) ^ 2 := by nlinarith
  have h₃ : (12 * k ^ 4) ^ (s - 1) ≤ ((2 * k + 2) ^ 4) ^ s :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
  have h : (2 * s + 8) * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤ w673512 s k :=
    calc _ = (2 * s + 8) * 15 * (16 * k ^ 4) * (4 * (k ^ 2 + k)) * (12 * k ^ 4) ^ (s - 1) := by
          generalize (12 * k ^ 4) ^ (s - 1) = w
          ring
      _ ≤ (2 * k + 2) ^ 2 * (2 * k + 2) ^ 4 * (2 * k + 2) ^ 4 * (2 * k +
          2) ^ 2 * ((2 * k + 2) ^ 4) ^ s :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ (by omega)) h₂) h₃
      _ = _ := by
        rw [w673512, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add, add_comm _ (4 * s)]
  have pos : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) := by positivity
  rw [w009671 k s hk, mul_one_div, div_le_div_iff₀
      (Nat.cast_pos.2 (by unfold w673512; positivity))
    (Nat.cast_pos.2 pos), one_mul]
  generalize 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) = w at h
  exact_mod_cast h

theorem w266498 {k : ℕ} (hk : 1 ≤ k) (a s n : ℕ) :
    (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / w004386 k s) ≤
        w564828.w783123 a s n k := by
  have q := w406357 k
  have hX := w623776 (s := s) hk le_rfl
  rw [w009671 k s hk, one_div_one_div]
  generalize 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) = w at hX
  have h₁ : (2 * k + 2) ^ 4 ≤ (2 * k + 2) ^ (4 * s + 11) :=
      Nat.pow_le_pow_right (by omega) (by omega)
  have h₂ : 4 * (2 * k + 2) ^ (4 * s + 11) ≤ (2 * k + 2) ^ (4 * s + 11 + 1) := by
    rw [pow_succ' _ (4 * s + 11)]
    exact Nat.mul_le_mul_right _ (by omega)
  have h₃ : 8 * k ^ 4 + 2 ≤ (2 * k + 2) ^ 4 := by omega
  have h₄ : 32 * k ^ 4 + 1 + w ≤ (2 * k + 2) ^ (4 * s + 11 + 1) := by
    generalize (2 * k + 2) ^ (4 * s + 11 + 1) = y at h₂
    generalize (2 * k + 2) ^ (4 * s + 11) = x at hX h₁ h₂
    omega
  have h₅ := Nat.mul_le_mul (Nat.pow_le_pow_left h₃ s) h₄
  rw [← pow_mul, ← pow_add] at h₅
  have h : (8 * k ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + w) ≤
      w564828.w783123 a s n k :=
    h₅.trans (Nat.pow_le_pow_right (by omega)
        (le_trans (by omega) (Nat.le_add_left (10 * (s + 2)) _)))
  generalize w564828.w783123 a s n k = R at h
  exact_mod_cast h

theorem w749685 (hS : w846084.w158538 w846084.w892680) (ι κ φ : Type)
    [Fintype ι] [Fintype κ] [Fintype φ] {n s a k J₀ J₁ Q : ℕ} (hι : Fintype.card ι ≤ a)
    (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (ha : 0 < a) (hak : a ≤ k) (hn : 0 < n)
    (hnk : n ≤ k) (hs : s ≤ k) (h₀ : J₀ ≤ J₁)
    (h₁ : (Q + 1) * w564828.w783123 a s n k ≤ J₁)
    (hF : ∀ (T : w673368) (w441847 : T.V → ℝ), T.n = n → T.k =
        w564828.w783123 a s n k → T.v855993 →
      (∀ l, T.τ l ≤ 1) → Fintype.card T.ι ≤ (2 * s + 3) * a → 4 ≤ w673512 s k →
      w522312 T w441847 (1 / w673512 s k) → w123803 T w441847 (1 / w673512 s k) J₀ Q) :
    w157367 ι κ φ n s k J₁ ((Q + 1) * w564828.w783123 a s n
        k) := by
  letI := w868022 a s n
  have hk : 1 ≤ k := hn.trans_le hnk
  have w865349 : w949130 ι κ φ n s k :=
    w653270 hι hκ hφ ha hak hn hnk hs
        (E := (4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2)) rfl
      le_rfl (min_le_left (w846084.w892680 (Fintype.card ι) n (w310640 k s))
          (w424983 (Fintype.card ι) n (w310640 k s)))
  have four : 4 ≤ w673512 s k := le_trans (by omega) (Nat.le_self_pow (by omega) (2 * k + 2))
  refine w461425 (w848980 a s n hS) h₀ h₁ (hι.trans hak) (hκ.trans hak)
      (hφ.trans hak) hn hnk w865349
    (by positivity) (w250139 hk hs) (w266498 hk a s n)
    fun x wf hτ sp => hF _ _ rfl rfl wf hτ ?_ four sp
  show Fintype.card (w988133 ι κ φ s) ≤ _
  exact w470253 hι hκ hφ ha

theorem w244005 : w035431 := fun hS _ hF ι κ φ _ _ _ _ _ _ _ hι hκ hφ ha hak hn hnk hs =>
  w749685 hS ι κ φ hι hκ hφ ha hak hn hnk hs
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _))) le_rfl
    fun T w441847 w536135 w630199 wf hτ hc hE sp => by simpa only [w536135, w630199] using hF T w441847 _ _ wf hτ hc hE sp

end w403962.w895625
