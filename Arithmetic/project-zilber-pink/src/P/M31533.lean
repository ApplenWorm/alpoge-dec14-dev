module

public import P.M99299
public import P.M81862

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466 w357961.w904492

variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {k : ℕ}

theorem w886880 (D : v999155 M k) (D' : v999155 M (k + 1)) (hg : ∀ v : Fin k, D'.g v.castSucc = D.g v)
    (hz : ∀ v : Fin k, D'.z v.castSucc = D.z v) (hR : ∀ v : Fin k, D'.R v.castSucc = D.R v)
    {p : K × K} (hp : p ≠ 0) :
    (w225675 (D'.v565840.v892529 p) ^ 2 - w225675 (D.v565840.v892529 p) ^ 2) / 2 - w225675 (D'.z (Fin.last k)) ^ 2 ≤
      D.v565840.w625229 (D'.g (Fin.last k)) (D'.z (Fin.last k)) (D'.R (Fin.last k)) := by
  classical
  let w109557 : v999155 M (k + 1) :=
    { D' with
      z := fun v => if v = Fin.last k then 0 else D'.z v
      int := fun v => by
        show w327685 (if v = Fin.last k then 0 else D'.z v) (D'.R v)
        by_cases h : v = Fin.last k
        · rw [if_pos h]
          exact w327685.v665726.mono (Nat.zero_le _)
        · rw [if_neg h]
          exact D'.int v }
  have w783857 : ∀ v : Fin k, ∃ c : K, w109557.g (Fin.castSuccEmb v) 0 = c • D.g v 0 := fun v =>
    ⟨1, by simp [w109557, hg v]⟩
  have w100591 : ∀ v : Fin k, w109557.z (Fin.castSuccEmb v) = (D.z v).v933416 (((fun _ : Fin k => (0 : ℤ)) v : ℤ) : ℝ) := by
    intro v
    simp [w109557, hz v]
  have w501297 : ∀ w ∉ Set.range (Fin.castSuccEmb : Fin k ↪ Fin (k + 1)), w109557.z w = 0 := by
    intro w hw
    have hwl : w = Fin.last k := by
      by_contra w713276
      exact hw ⟨w.castPred w713276, by simp⟩
    simp [w109557, hwl]
  have hD0 : w109557.v565840 = D.v565840 := by
    apply w160887
    funext a
    have := w308155 D w109557 Fin.castSuccEmb (fun _ => (0 : ℤ)) w783857 w100591 w501297 a
    simpa using this
  set nd : Fin (k + 1) → OnePoint K := fun v => w763850 (D'.g v) with hnd
  have hinj : Function.Injective nd := w412434 D'
  set N : Finset (OnePoint K) := Finset.univ.image nd with w902749
  let z' : OnePoint K → M.F := fun s => if h : ∃ v, nd v = s then D'.z h.choose else 0
  let z0 : OnePoint K → M.F := fun s => if s = nd (Fin.last k) then 0 else z' s
  have hz' : ∀ v, D'.z v = z' (nd v) := by
    intro v
    have h : ∃ w, nd w = nd v := ⟨v, rfl⟩
    show D'.z v = if h : ∃ w, nd w = nd v then D'.z h.choose else 0
    rw [dif_pos h, hinj h.choose_spec]
  have w333658 : ∀ v, w109557.z v = z0 (nd v) := by
    intro v
    show (if v = Fin.last k then 0 else D'.z v) = (if nd v = nd (Fin.last k) then 0 else z' (nd v))
    by_cases w573381 : v = Fin.last k
    · rw [if_pos w573381, if_pos (by rw [w573381])]
    · have w713276 : nd v ≠ nd (Fin.last k) := fun h => w573381 (hinj h)
      rw [if_neg w573381, if_neg w713276]
      exact hz' v
  have hN : ∀ s, s ∈ N ↔ s ∈ Set.range nd := by
    intro s
    simp [w902749]
  have w008876 : ∀ v, D'.v957874 v (v749107 (nd v)) = 0 := fun v => w868501 (D'.g v)
  have w171599 : ∀ v, w109557.v957874 v (v749107 (nd v)) = 0 := w008876
  have H0 := v999155.w882868 w109557 (w143928.v122109 K) N z0 nd hN w171599 w333658
  have H' := v999155.w882868 D' (w143928.v122109 K) N z' nd hN w008876 hz'
  have w570654 := (H0.v888235 H').2
  rw [hD0] at w570654
  have w627839 : nd (Fin.last k) ∈ N := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hx : z' (nd (Fin.last k)) = D'.z (Fin.last k) := (hz' _).symm
  have w162554 : z0 (nd (Fin.last k)) = 0 := if_pos rfl
  have hoff : ∀ s, s ≠ nd (Fin.last k) → z0 s = z' s := fun s hs => if_neg hs
  have hdist : ∑ s ∈ N, dist (z0 s) (z' s) = w225675 (D'.z (Fin.last k)) := by
    rw [Finset.sum_eq_single_of_mem (nd (Fin.last k)) w627839]
    · rw [w162554, hx]
      have := w809199 (0 : M.F) (D'.z (Fin.last k))
      rwa [w305512] at this
    · intro s _ hs
      rw [hoff s hs, dist_self]
  have w498103 : w628217.w943908 N z' (D.v565840.w034975 (w143928.v122109 K) 0) - w628217.w943908 N z0 (D.v565840.w034975 (w143928.v122109 K) 0) =
      w628217.v748064 (nd (Fin.last k)) (D'.z (Fin.last k)) (D.v565840.w034975 (w143928.v122109 K) 0) := by
    unfold w628217.w943908
    rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single_of_mem (nd (Fin.last k)) w627839]
    · rw [w162554, hx, w628217.w831344, sub_zero]
    · intro s _ hs
      rw [hoff s hs, sub_self]
  have hcon : w628217.v748064 (nd (Fin.last k)) (D'.z (Fin.last k)) (D.v565840.w034975 (w143928.v122109 K) 0) =
      D.v565840.w625229 (D'.g (Fin.last k)) (D'.z (Fin.last k)) (D'.R (Fin.last k)) := by
    have w432456 : (w143928.v122109 K).v485831 0 (nd (Fin.last k)) = nd (Fin.last k) := v833934 _ _
    rw [w569116.w221622, w432456]
    simp only [w143928.w942178, one_smul, NNReal.coe_one, div_one]
    show D.v565840.v748064 (w004295 (w763850 (D'.g (Fin.last k)))) (D'.z (Fin.last k)) = _
    rw [w090837 D.v565840 (D'.det _), w569116.w588048 (D'.det _) D.v565840 (D'.int _)]
  have hn1 : w225675 (D'.v565840.w034975 (w143928.v122109 K) 0) ^ 2 = w225675 (D'.v565840.v892529 p) ^ 2 := by
    rw [← w206583, w569116.w034041, w569116.w439138 _ hp]
  have hn2 : w225675 (D.v565840.w034975 (w143928.v122109 K) 0) ^ 2 = w225675 (D.v565840.v892529 p) ^ 2 := by
    rw [← w206583, w569116.w034041, w569116.w439138 _ hp]
  rw [w498103, hdist, hcon, hn1, hn2] at w570654
  linarith

theorem w027771 (D : v999155 M k) {ζ : ℝ} (hζ : ∀ v, w225675 (D.z v) ≤ ζ) {p : K × K} (hp : p ≠ 0) :
    D.v565840.v201174 ≤ ((k : ℝ) ^ 2 * ζ ^ 2 - w225675 (D.v565840.v892529 p) ^ 2) / 2 := by
  have w795580 := D.w264937
  unfold v999155.w943908 at w795580
  rw [D.v565840.w439138 hp] at w795580
  have w925635 : ∀ v, D.v565840.w625229 (D.g v) (D.z v) (D.R v) ≤ ζ * w225675 (D.v565840.v892529 p) := by
    intro v
    have h1 := (w072233 (D.det v) D.v565840 (D.z v) (D.R v) (D.int v)).2
    have hp' : ((-(D.g v) 0 1, (D.g v) 0 0) : K × K) ≠ 0 := by
      intro h
      apply D.det v
      have w254759 : (D.g v) 0 1 = 0 := by simpa using congrArg Prod.fst h
      have w783849 : (D.g v) 0 0 = 0 := by simpa using congrArg Prod.snd h
      rw [Matrix.det_fin_two, w254759, w783849]
      ring
    have e1 := D.v565840.w439138 hp
    have e2 := D.v565840.w439138 hp'
    have h2 : w225675 (D.v565840.v892529 (-(D.g v) 0 1, (D.g v) 0 0)) ≤ w225675 (D.v565840.v892529 p) := by
      nlinarith [w603083 (D.v565840.v892529 (-(D.g v) 0 1, (D.g v) 0 0)), w603083 (D.v565840.v892529 p)]
    calc D.v565840.w625229 (D.g v) (D.z v) (D.R v) ≤ w530770 (D.z v) (D.v565840.v892529 (-(D.g v) 0 1, (D.g v) 0 0)) := h1
      _ ≤ |w530770 (D.z v) (D.v565840.v892529 (-(D.g v) 0 1, (D.g v) 0 0))| := le_abs_self _
      _ ≤ w225675 (D.z v) * w225675 (D.v565840.v892529 (-(D.g v) 0 1, (D.g v) 0 0)) := w248048 _ _
      _ ≤ ζ * w225675 (D.v565840.v892529 p) :=
        mul_le_mul (hζ v) h2 (w603083 _) ((w603083 _).trans (hζ v))
  have hsum : ∑ v, D.v565840.w625229 (D.g v) (D.z v) (D.R v) ≤ k * (ζ * w225675 (D.v565840.v892529 p)) := by
    calc ∑ v, D.v565840.w625229 (D.g v) (D.z v) (D.R v) ≤ ∑ _v : Fin k, ζ * w225675 (D.v565840.v892529 p) :=
          Finset.sum_le_sum fun v _ => w925635 v
      _ = k * (ζ * w225675 (D.v565840.v892529 p)) := by simp
  nlinarith [sq_nonneg ((k : ℝ) * ζ - w225675 (D.v565840.v892529 p))]

end w883580
