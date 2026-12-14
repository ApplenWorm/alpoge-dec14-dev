import P.M12966

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973 w092630)
open w439130.V.v748001 (w714333 w130144)

namespace w229084

theorem w796526 (w727006 : v748001.w800262) {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {c c' : ℝ} (h : c ≤ c')
    {a : WittVector p S} (ha : w130144 p K n w c a) : w130144 p K n w c' a := fun j hj =>
  (w727006 p K n η S w).1 (by gcongr) (ha j hj)

theorem w731893 (w727006 : v748001.w800262) {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {s r : ℕ} {φ : Type} (P : w308973 s r φ)
    (z : v295377 s r φ (WittVector p S)) (g j : ℕ) (hν : ∀ l a, w130144 p K n w g (z.ν l a)) (l : Fin s ⊕ Fin r)
    (a : Fin (s + r)) : w130144 p K n w g (P.v761929 z j l a) := by
  have hint := (w727006 p K n η S w).2.2.2.2.1
  have h0 : w130144 p K n w g (0 : WittVector p S) :=
    w796526 w727006 (Nat.cast_nonneg g) (by simpa using hint 0)
  have h1 : w130144 p K n w g (1 : WittVector p S) :=
    w796526 w727006 (Nat.cast_nonneg g) (by simpa using hint 1)
  unfold w308973.v761929
  split_ifs
  · exact hν _ _
  · exact h1
  · exact h0

end w229084

theorem w351430 : w229084 := by
  intro w727006 normal w039507 weight w713816 p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 I hC hΓ hk
    w285542 hI hN
  have hsize := hC.size
  have hT := hC.degree_lt
  have hg3 : g * g ≤ (g + 1) ^ 3 := by nlinarith [Nat.zero_le g]
  have hg1 : g + 1 ≤ (g + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hgk : g ≤ k := by omega
  have hle : ((g : ℕ) : ℝ) ≤ ((2 * g : ℕ) : ℝ) := by exact_mod_cast (by omega : g ≤ 2 * g)
  set A : Finset (Fin (s + r)) := Finset.univ.filter (fun a => (a : ℕ) < s) with hA
  have key := normal p m Γ θ' θ k (2 * g) K S (Fin s) (Fin r) (Fin (s + r)) η ρ Q z.x (P.w046266 z s) A w 𝔅 I hΓ
    ?_ ?_ ?_ ?_ ?_ ?_ w285542 hI ?_
  · have hrel : w712334 p K (m + 1) k (fun i : Fin r × Option A => i.2.elim (w092630 p K z.x (ρ i.1))
          fun a => ∑ l, w092630 p K z.x (pderiv l (ρ i.1)) * P.w046266 z s l a) ≤ w573508 p m k ρ z := by
      have h := w713816 p K S (Fin r × Option (Fin s)) (Fin r × Option A) (m + 1) k k
        (v064536 (fun i => (ρ i).map (WittVector.map (algebraMap K S))) z)
        (fun i => (i.1, i.2.map fun a : A => ⟨a.1, (Finset.mem_filter.1 a.2).2⟩)) le_rfl
      unfold w573508
      convert h using 2
      funext ⟨i, a⟩
      rcases a with _ | ⟨a, ha⟩
      · simp [v064536, w092630, eval_map]
      · have ha' : (a : ℕ) < s := (Finset.mem_filter.1 ha).2
        simp only [Option.elim, Function.comp_apply, v064536, w308973.w046266, w308973.v761929,
          ha', and_self, ↓reduceDIte, pderiv_map, eval_map]
        rfl
    exact (mul_le_mul' (sup_le_sup_left hrel _) le_rfl) key
  · simp; omega
  · intro i; exact (hC.equations i).trans hgk
  · refine weight p m K (Fin s ⊕ Fin r) Q k fun b hb => ?_
    have hsr : (s + r) * (D + 1) ≤ k :=
      (Nat.mul_le_mul (by omega : s + r ≤ g) (by omega : D + 1 ≤ g)).trans (by omega)
    calc ∑ l, w731930 p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
          Finset.sum_le_sum fun l _ => hC.w113122.2.1 b hb l
      _ = (s + r) * (D + 1) * p ^ m := by simp [mul_assoc]
      _ ≤ k * p ^ m := Nat.mul_le_mul_right _ hsr
  · exact w039507 p m K (Fin s) (Fin r) ρ θ θ g k Q le_rfl hgk hC.w314307
  · intro l
    have hx : w130144 p K (m + 1) w g (z.x l) := (hC.elements.1 l).1
    refine ⟨w229084.w796526 w727006 hle hx, fun a => ?_⟩
    have h := (w727006 p K (m + 1) η S w).2.2.2.2.2.2.1 g g _ _ hx
      (w229084.w731893 w727006 P z g s (fun l a => (hC.elements.1 l).2 a) l a)
    show w130144 p K (m + 1) w ((2 * g : ℕ) : ℝ) (z.x l * P.v761929 z s l a)
    rw [two_mul]
    exact h
  · obtain ⟨h1, a', ha', h2⟩ := hC.w316947
    exact ⟨w229084.w796526 w727006 hle h1, a', ha', w229084.w796526 w727006 hle h2⟩
  · have hc : Aᶜ = Finset.univ.filter (fun i : Fin (s + r) => s ≤ (i : ℕ)) := by
      ext i
      simp [hA]
    rw [hc]
    have h1 := Nat.mul_le_mul_right (p ^ m) hC.w849280.2.2.1
    rw [add_mul, add_mul] at h1
    omega

end w439130.w078010
