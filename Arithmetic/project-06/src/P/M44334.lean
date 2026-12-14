import P.M00775
import P.M59446

open MvPolynomial Finsupp
noncomputable section
namespace w439130.w846084
open w357961.w560388.w846893 w357961.w560388.w846893.w711854

private abbrev w387001 (K : Type) [Field K] {r n : ℕ} (S : Set (v973332 (w158898 r n))) :
    Subalgebra K (v129527 (v129527 K (w158898 r n)) (w158898 r n)) :=
  (MvPolynomial.mapAlgHom (σ := v973332 (w158898 r n)) (supported K S).val).range

private theorem w265059 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {r n : ℕ} {S : Set (v973332 (w158898 r n))}
    (hS : v696127 S) {u : v973332 (w158898 r n)} (hu : u ∈ S) :
    w073250 p (w158898 r n) K (X u) ∈ w387001 K S := by
  have hC : ∀ t ∈ S, C (X t) ∈ w387001 K S := fun t ht =>
    ⟨C ⟨X t, w146260 ht⟩, by simp⟩
  have hX : ∀ t, (X t : v129527 (v129527 K (w158898 r n)) (w158898 r n)) ∈ w387001 K S := fun t => ⟨X t, by simp⟩
  have hc : v978183 p K u ∈ w387001 K S :=
    w419313 u (w387001 K S).toSubring
      (fun t ht => hC t (hS u hu t ht.1 ht.2.le)) fun t _ => hX t
  have h : w073250 p (w158898 r n) K (X u) = v978183 p K u + C (X u) + X u := by rw [v978183]; ring
  rw [h]
  exact add_mem (add_mem hc (hC u hu)) (hX u)

theorem w150834 : w794885 := by
  intro p _ K _ r n S hS I F hF
  have hle : supported K S ≤ (w387001 K S).comap (w073250 p (w158898 r n) K) :=
    Algebra.adjoin_le (by rintro _ ⟨u, hu, rfl⟩; exact w265059 p K hS hu)
  obtain ⟨G, hG⟩ := hle hF
  have hG' : MvPolynomial.mapAlgHom (supported K S).val G = w073250 p (w158898 r n) K F := hG
  change ((w073250 p (w158898 r n) K) F).coeff I ∈ supported K S
  rw [← hG']
  simp [MvPolynomial.mapAlgHom]

end w439130.w846084
