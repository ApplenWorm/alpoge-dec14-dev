import P.M12966

noncomputable section
namespace w439130.w078010.w768940
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492 w439130.w078010

variable {p : ℕ} [Fact p.Prime]

def w347241 {κ κ' : Type} (n : ℕ) (f : κ' → κ) (v : v973332 fun _ : κ' => n) : v973332 fun _ : κ => n :=
  ⟨(f v.1.1, v.1.2), v.2⟩

omit [Fact p.Prime] in
theorem w772912 {κ κ' : Type} {n : ℕ} (f : κ' → κ) (a : v174850 fun _ : κ' => n) :
    v957260 p (1 : κ → ℝ) (Finsupp.mapDomain (w347241 n f) a) = v957260 p 1 a := by
  unfold v957260
  rw [Finsupp.weight_apply, Finsupp.weight_apply]
  exact (Finsupp.sum_mapDomain_index (h := fun (i : v973332 fun _ : κ => n) (c : ℕ) => c • ((1 : κ → ℝ) i.1.1 * w269440 p i))
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)).trans rfl

theorem w701161 {κ κ' R : Type} [CommRing R] {n : ℕ} (f : κ' → κ) {γ γ' : ℝ} (h : γ ≤ γ')
    {P : v129527 R fun _ : κ' => n} (hP : P ∈ w271546 p (fun _ : κ' => n) R 1 γ) :
    rename (w347241 n f) P ∈ w271546 p (fun _ : κ => n) R 1 γ' := by
  rw [w606670] at hP ⊢
  intro b hb
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ P b (mem_support_iff.1 hb)
  rw [w772912]
  exact (hP u (mem_support_iff.2 hu)).trans h

theorem w550806 {κ κ' R : Type} [CommRing R] {n : ℕ} (f : κ' → κ) {γ : ℝ} {P : v129527 R fun _ : κ' => n}
    (hP : P ∈ w360719 p (fun _ : κ' => n) R 1 γ) : rename (w347241 n f) P ∈ w360719 p (fun _ : κ => n) R 1 γ := by
  rw [w910113] at hP ⊢
  intro b hb
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ P b (mem_support_iff.1 hb)
  rw [w772912]
  exact hP u (mem_support_iff.2 hu)

end w768940

open MvPolynomial

theorem w562330 : w768940 := by
  intro p _ K S κ κ' _ _ _ n k k' r e hk y hy
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hy
  refine Submodule.mem_map.2 ⟨rename (w768940.w347241 n e) P,
    ⟨w768940.w550806 e hP.1, w768940.w701161 e (Nat.cast_le.2 hk) hP.2⟩, ?_⟩
  show aeval _ (rename _ P) = aeval _ P
  rw [aeval_rename]
  rfl

end w439130.w078010
