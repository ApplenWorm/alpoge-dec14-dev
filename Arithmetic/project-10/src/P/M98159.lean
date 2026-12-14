module
public import P.M32935
public import P.M51417
public import P.M61967
public import P.M09297
public import P.M74870
public import P.M27599
public import P.M92046
public import P.M10025
public import P.M81379
public import P.M40339
public import P.M14158
public import P.M54134
public import P.M09593
public import P.M13555
public import P.M50752
public import P.M27869
public import P.M86230
public import P.M29582
public import P.M40929
public import P.M74811
public import P.M54343
public import P.M50378
public import P.M65614
public import P.M39201
public import P.M40054
public import P.M72507

@[expose] public section

namespace w439130.w966260.v534810
open w439130.w966260.Core w439130.w966260.w930355

def w652623 (G₀ : ℕ → ℕ) (P : (ℕ → ℕ) → Prop) : Prop := ∀ G : ℕ → ℕ, (∀ b, G₀ b ≤ G b) → P G

def w054115 : ℕ → ℕ := w671418 w549963.w017038 w314825

def w638529 (field exchange coords : ℕ → ℕ) (b : ℕ) : ℕ :=
  field b + exchange b + w406237 coords b + w054115 b + w261752.w386924 w549963.w017038 w054115 b

def w141935 (w691511 height data extra : ℕ → ℕ) (b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (b + 1), (w691511 i + w218129 i + height i + data i + extra i + 100 * (i + 1) ^ 5)

theorem w575072 : w740872 := w629616 w557204

theorem w488817 : w999631 := w658738 w220073 w575072

theorem w193534 : w945755 w549963.w017038 := by
  intro X b s K _ 𝒟 hX hs hK
  refine ⟨fun f hf => ⟨w549963.w742044 hX hf, fun i => ?_⟩, fun v w573381 => ?_, fun ι _ v P hι w573381 hP => ?_⟩
  · exact w003757.w471977 w220073 hX
      (w549963.w448724 w220073 w848758 w488817 w509024 hX 𝒟 i hs hK hf)
      (by unfold w549963.w017038; omega)
  · exact w003757.w471977 w220073 hX
      (w549963.w730624 w220073 w848758 w488817 w509024 hX 𝒟 hs hK v w573381)
      (by unfold w549963.w017038; omega)
  · exact w003757.w471977 w220073 hX (w549963.w825983 w220073 hX v P hι w573381 hP)
      (by unfold w549963.w017038; omega)

theorem w025616 : w017585 w314825 := fun d b =>
  ⟨w315336 b, w315336 b ^ d.factorial, w172417 b, w236076 b, fun K _ ζ x =>
    ⟨w082926 ζ x b, by rw [map_pow, w082926]; rfl⟩⟩

theorem w051611 : w652623 w054115 w552547 := by
  intro G hG X b₀ b s d t c 𝔽 hX hb₀ hs hd a
  have mono : Monotone w314825 := fun _ _ h =>
    Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.factorial_le h) 3)
  obtain ⟨h₁, h₂⟩ := w506106 w220073 w440956 w193534 w025616 mono
    𝔽 hX hb₀ hs hd a
  exact ⟨w003757.w471977 w220073 hX (w767764 hX h₂) (hG b),
    w003757.w471977 w220073 hX (w767764 hX h₁) (hG b)⟩

theorem w341311 : w652623 (w261752.w386924 w549963.w017038 w054115) w675444 := by
  intro G hG X b₀ b₁ b s d t c 𝔽 𝒟 S 𝒯 hX hb₀ hb₁ hs hd hc φ
  obtain ⟨h₀, h₁⟩ := w261752.w920873 w848758 w220073 w193534
    (w051611 _ fun _ => le_rfl) X b₀ b₁ b s d t c 𝔽 𝒟 S 𝒯 hX hb₀ hb₁ hs hd hc φ
  exact ⟨h₀, w003757.w471977 w220073 hX h₁ (hG b)⟩

theorem w700111 {field exchange coords : ℕ → ℕ} (hF : w652623 field w797187)
    (hE : w652623 exchange w742051) (hC : w009733 coords) :
    w652623 (w547656 (w638529 field exchange coords)) w344966 := fun _ hG =>
  w736907 w220073 w848758 (hF _ fun b => by unfold w638529; omega) w440956
    (w702974 _ w509024 (hE _ fun b => by unfold w638529; omega))
    (w070716 w220073 w364708 w575072 w488817 hC fun b => by unfold w638529; omega)
    (w051611 _ fun b => by unfold w638529; omega)
    (w341311 _ fun b => by unfold w638529; omega) w098105 (w201744 w258969)
    (w302423 w509024 w727433 w188117 w302804) hG

theorem w412545 : w652623 w218129 w558775 := by
  intro G hG X b d F _ _ x₀ hd hX hb S
  refine (w550754 X b d F x₀ hd hX hb S).trans_le ?_
  have w463900 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG b) w463900

theorem w748080 {w927159 w691511 height data : ℕ → ℕ} {w668957 : ℕ → ℕ → ℕ} (hV : w537669 w927159 w668957)
    (hD : w652623 w691511 w393822) (hH : w652623 height w757616) (hA : w652623 data w344966) (hP : w551459)
    (d n : ℕ) :
    w351061.w725609 d (1 / (n + 1)) (w704379 (w141935 w691511 height data fun b => w927159 (w491716 b))
      (fun b m => 2 * w509768 w491716 w668957 b m) d n) := by
  have hle : ∀ b, w691511 b + w218129 b + height b + data b + w927159 (w491716 b) + 100 * (b + 1) ^ 5 ≤
      w141935 w691511 height data (fun b => w927159 (w491716 b)) b := fun b =>
    Finset.single_le_sum (f := fun i => w691511 i + w218129 i + height i + data i + w927159 (w491716 i) +
      100 * (i + 1) ^ 5) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ b)
  have hmono : Monotone (w141935 w691511 height data fun b => w927159 (w491716 b)) := fun _ _ h =>
    Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h))
  have hsum : ∀ b, w691511 b + w218129 b + height b + data b + w927159 (w491716 b) ≤
      w141935 w691511 height data (fun b => w927159 (w491716 b)) b := fun b => (Nat.le_add_right _ _).trans (hle b)
  exact w916216 hV w250979 w742156 hmono (fun b => (Nat.le_add_left _ _).trans (hle b))
    (fun b => (Nat.le_add_left _ _).trans (hsum b)) (hD _ fun b => le_trans (by omega) (hsum b))
    (w412545 _ fun b => le_trans (by omega) (hsum b)) (hH _ fun b => le_trans (by omega) (hsum b))
    (hA _ fun b => le_trans (by omega) (hsum b)) hP w561311 w934095 d n

end w439130.w966260.v534810
