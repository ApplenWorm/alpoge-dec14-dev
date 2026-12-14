module

public import P.M83759
public import P.M55779
public import P.M13931
public import P.M44466
public import P.M30651

@[expose] public section

noncomputable section

namespace w920300.w403676.w808617

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial

variable {A : v746865} {k : ℕ} (F : w831772 A k)

theorem w068905 (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (w457901 : b ∣ 2 * F.w669257)
    {B : ℕ → w657597 A.M} (hB : Antitone B) (hfin : ∀ i, (B i).w015542) {t : ℕ} (ht : t < 2 * F.w669257 / b) :
    (v113546 (A.pl ℓ).T ((A.w199037 ℓ (F.w255194 b B)).map F.v139598) (fun s => w544013 F b (s * b)) t).map
        (w544013 F b (t * b)) ≤
      F.w646086 ℓ (B (2 * F.w669257 - t * b)) b (2 * F.w669257 - t * b) := by
  have hm : t * b + b ≤ 2 * F.w669257 := by
    have h1 : t + 1 ≤ 2 * F.w669257 / b := ht
    calc t * b + b = (t + 1) * b := by ring
      _ ≤ 2 * F.w669257 / b * b := Nat.mul_le_mul_right _ h1
      _ ≤ 2 * F.w669257 := Nat.div_mul_le_self _ _
  have w950397 : w618940.w155258 F (t * b) = 1 - w618940.w587591 F (t * b) := by
    unfold w618940.w155258 w618940.w587591
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
    congr 1
    funext q
    split_ifs <;> omega
  have w539582 : (A.w199037 ℓ (F.w255194 b B) ⊓ v747052.Sub.v663963 (w618940.w587591 F (t * b)) ⊥).map
      (w618940.w155258 F (t * b)) =
      A.w199037 ℓ (F.w255194 b B) ⊓ v747052.Sub.v663963 (w618940.w587591 F (t * b)) ⊥ := by
    letI : Module ℤ (A.pl ℓ).T.W := (A.pl ℓ).T.mod
    have key : ∀ y ∈ (A.w199037 ℓ (F.w255194 b B) ⊓ v747052.Sub.v663963 (w618940.w587591 F (t * b)) ⊥).1,
        v089970 (A.pl ℓ).T.W (w618940.w155258 F (t * b)) y = y := by
      intro y hy
      have h0 := v747052.Sub.v205885.1 (v747052.Sub.v186788.1 inf_le_right hy)
      simp only [v747052.Sub.v254729, Submodule.mem_bot] at h0
      rw [w950397, w234840, v834731, h0, sub_zero]
    ext x
    rw [v747052.Sub.v501117]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [key y hy]; exact hy
    · intro hx
      exact ⟨x, hx, key x hx⟩
  calc _ ≤ ((A.w199037 ℓ (F.w255194 b B) ⊓ v747052.Sub.v663963 (w618940.w587591 F (t * b)) ⊥).map F.v139598).map
          (w544013 F b (t * b)) :=
        v747052.Sub.v146988 _ (w618940.w911610 F ℓ hb w457901 hB hfin ht)
    _ = (A.w199037 ℓ (F.w255194 b B) ⊓ v747052.Sub.v663963 (w618940.w587591 F (t * b)) ⊥).map
          (w618940.w447979 F b (t * b)) := by
        conv_lhs => rw [← w539582]
        rw [v747052.Sub.v708928, v747052.Sub.v708928,
          w618940.w023329 F hm]
    _ ≤ _ := w618940.w504823 F ℓ hb w457901 hB hfin ht

end w920300.w403676.w808617
