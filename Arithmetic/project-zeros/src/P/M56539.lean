module
public import P.M37875
public import P.M99878

@[expose] public section

noncomputable section

namespace w920300.w403676.v774328.w175802.w601811

open w357961 w903466

theorem w301377 {L : Type*} [w694147 L] {x y : w560912 L}
    (hx : ∀ a : ℝ, x.step a = x.step ((⌈a⌉ : ℤ) : ℝ)) (hy : ∀ a : ℝ, y.step a = y.step ((⌈a⌉ : ℤ) : ℝ)) (c : ℝ) :
    (x ⊞₂ y).step c = (x ⊞₂ y).step ((⌈c⌉ : ℤ) : ℝ) := by
  set F : ℝ → L := fun c' => ⨆ a, x.step a ⊓ y.step (c' - a)
  have hanti : Antitone F := fun c₁ c₂ h =>
    iSup_mono fun a => inf_le_inf_left _ (y.anti (by linarith))
  have w036682 : ∀ c', F c' ≤ F ((⌈c'⌉ : ℤ) : ℝ) := by
    intro c'
    refine iSup_le fun a => ?_
    refine le_trans ?_ (le_iSup (fun a' => x.step a' ⊓ y.step (((⌈c'⌉ : ℤ) : ℝ) - a')) ((⌈a⌉ : ℤ) : ℝ))
    rw [hx a, hy (c' - a)]
    refine inf_le_inf_left _ (y.anti ?_)
    have h1 := Int.ceil_add_le (c' - a) a
    rw [sub_add_cancel] at h1
    have h2 : ((⌈c'⌉ : ℤ) : ℝ) ≤ ((⌈c' - a⌉ : ℤ) : ℝ) + ((⌈a⌉ : ℤ) : ℝ) := by exact_mod_cast h1
    linarith
  apply le_antisymm
  · rw [w560912.w823686 x y ((⌈c⌉ : ℤ) : ℝ)]
    refine le_iInf₂ fun c' hc' => ?_
    have w120835 : c' < ((⌈c⌉ : ℤ) : ℝ) := hc'
    have hn : ⌈c'⌉ ≤ ⌈c⌉ := Int.ceil_le.mpr w120835.le
    have w005232 := Int.ceil_lt_add_one c
    have hnr : ((⌈c'⌉ : ℤ) : ℝ) ≤ ((⌈c⌉ : ℤ) : ℝ) := by exact_mod_cast hn
    have w110546 : ((⌈c'⌉ : ℤ) : ℝ) - 1 + c < 2 * c := by linarith
    have w469865 : (((⌈c'⌉ - 1 : ℤ)) : ℝ) < (((⌈c'⌉ : ℤ) : ℝ) - 1 + c) / 2 := by push_cast; linarith
    have hm : ⌈c'⌉ - 1 < ⌈(((⌈c'⌉ : ℤ) : ℝ) - 1 + c) / 2⌉ := Int.lt_ceil.mpr w469865
    have hm' : ((⌈c'⌉ : ℤ) : ℝ) ≤ ((⌈(((⌈c'⌉ : ℤ) : ℝ) - 1 + c) / 2⌉ : ℤ) : ℝ) := by
      exact_mod_cast (by omega : ⌈c'⌉ ≤ ⌈(((⌈c'⌉ : ℤ) : ℝ) - 1 + c) / 2⌉)
    calc (x ⊞₂ y).step c ≤ F ((((⌈c'⌉ : ℤ) : ℝ) - 1 + c) / 2) := by
          rw [w560912.w823686]
          exact iInf₂_le _ (Set.mem_Iio.mpr (by linarith))
      _ ≤ F ((⌈(((⌈c'⌉ : ℤ) : ℝ) - 1 + c) / 2⌉ : ℤ) : ℝ) := w036682 _
      _ ≤ F ((⌈c'⌉ : ℤ) : ℝ) := hanti hm'
      _ ≤ F c' := hanti (Int.le_ceil c')
  · exact (x ⊞₂ y).anti (Int.le_ceil c)

end w920300.w403676.v774328.w175802.w601811
