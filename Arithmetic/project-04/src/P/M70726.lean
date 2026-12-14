module

public import P.M45620

@[expose] public section

namespace w387988.w593100

open w351061

theorem w978910 {B C : ℕ} (hr : w851068) (ho : w267284)
    (he : w674871 B) (hc : w183100 B C) : w299988 C := by
  intro F _ _ W p T hΔ hp h3 hT hst
  obtain ⟨ρ, hρ⟩ := hr F W p T hp hT hst
  obtain ⟨h0, hw⟩ := ho F W p T ρ hΔ hp h3 hT hρ
  exact hc F p _ ρ hp h3 h0 hw (he F W p T ρ hΔ hp h3 hT hρ)

theorem w326159 {C : ℕ} (ho : w852594) (hc : w515266 C) :
    w997772 C := fun F _ _ W p L hΔ hp h3 hf hg hd hfix =>
  hc F p _ hp (ho F W p L hΔ hp h3 hf hg hd hfix)

theorem w165065 (hs : w340536) (hl : w917284)
    (hz : w309048) (hj : w716368) {A : ℕ → ℕ → ℕ} (hA : w000510 A) (d : ℕ) :
    w674443 d (1 / 3600) (A d 3599) := by
  refine hs d _ _ (by norm_num) (by norm_num) ?_ hl hz hj
  have h := hA d 3599
  norm_num at h ⊢
  exact h

theorem w373190 {K : ℕ → ℕ} (hK : w539357 K) (n : ℕ) : 1 ≤ K n := by
  by_contra h
  have h0 : K n = 0 := by omega
  have h2 := hK n 1 1 2 one_pos one_pos (by norm_num) rfl
  rw [h0] at h2
  norm_num at h2

theorem w448785 (hi : w129370) (hh : w261845)
    (hm : w880273) (hg : w147991) {K : ℕ → ℕ} (hK : w539357 K) :
    w716492 (1 / 83) (K 82) := by
  have h1 : (1 : ℝ) ≤ K 82 := by exact_mod_cast w373190 hK 82
  refine hg _ _ (by norm_num) (by norm_num) h1 hm
    (hh _ _ (by norm_num) (by norm_num) h1 (hi _ _ ?_))
  have h := hK 82
  norm_num at h ⊢
  exact h

theorem w358109 (he : w525590) {H : ℕ → ℕ → ℕ}
    (hH : w627834 H) :
    w328126 fun d g => w999382 d (H d g) := fun F _ _ S g hS j hj =>
  he F _ j (hH F S g hS j hj)

theorem w629163 (hc : w470535) {c : ℕ → ℕ → ℕ}
    (he : w328126 c) : w896632 fun d g => w576438 d (c d g) :=
  fun F _ _ S g hS => (Set.encard_le_encard fun j hj => he F S g hS j hj).trans (hc F _ _)

end w387988.w593100
