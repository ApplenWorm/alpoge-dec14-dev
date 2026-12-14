import P.M62678
import P.M64377
import P.M39091
import P.M38878
import P.M04260

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106
open w357961 w357961.w560388.w846893 MvPolynomial
open w439130.E.w735106 (w056039 w844196 w568198 w147868 w927159 w110935 hom w913770 w307856 w951190 w179036 w024830)

namespace w511561

def w347241 {κ' κ : Type} (n : ℕ) (e : κ' → κ) (v : v973332 fun _ : κ' => n) : v973332 fun _ : κ => n :=
  ⟨(e v.1.1, v.1.2), v.2⟩

theorem w082368 {κ' κ : Type} (n : ℕ) {e : κ' → κ} (he : Function.Injective e) :
    Function.Injective (w347241 n e) := by
  intro v w h
  have h' := congrArg Subtype.val h
  simp only [w347241, Prod.mk.injEq] at h'
  exact Subtype.ext (Prod.ext (he h'.1) h'.2)

theorem w772912 {κ' κ : Type} (p n : ℕ) (e : κ' → κ) (a : v174850 fun _ : κ' => n) :
    v957260 p 1 (Finsupp.mapDomain (w347241 n e) a) = v957260 p 1 a := by
  unfold v957260
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb]
  | single v m => rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single]; rfl

theorem w864652 {κ' κ : Type} (p : ℕ) (K : Type) [Field K] (n k : ℕ) {e : κ' → κ}
    (he : Function.Injective e) {F : v129527 K fun _ : κ' => n}
    (hF : F ∈ w360719 p (fun _ : κ' => n) K 1 1 ⊓ w271546 p (fun _ : κ' => n) K 1 k) :
    rename (w347241 n e) F ∈ w360719 p (fun _ : κ => n) K 1 1 ⊓ w271546 p (fun _ : κ => n) K 1 k := by
  classical
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hF
  rw [w360719, mem_restrictSupport_iff] at h1
  rw [w271546, mem_restrictSupport_iff] at h2
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · rw [w360719, mem_restrictSupport_iff, support_rename_of_injective (w082368 n he),
        Finset.coe_image]
    rintro _ ⟨b, hb, rfl⟩
    show 1 ≤ v957260 p 1 _
    rw [w772912]
    exact h1 hb
  · rw [w271546, mem_restrictSupport_iff, support_rename_of_injective (w082368 n he),
        Finset.coe_image]
    rintro _ ⟨b, hb, rfl⟩
    show v957260 p 1 _ ≤ k
    rw [w772912]
    exact h2 hb

theorem w044791 {κ' κ : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (n k : ℕ)
    (r : w300491 p κ (v129527 K fun _ : ι => n)) {e : κ' → κ} (he : Function.Injective e) :
    w783971 p K n k (r ∘ e) ≤ w783971 p K n k r := by
  rintro _ ⟨F, hF, rfl⟩
  refine ⟨rename (w347241 n e) F, w864652 p K n k he hF, ?_⟩
  simp only [AlgHom.toLinearMap_apply, ev, aeval_rename]
  rfl

theorem w592440 {ι : Type} {s : ℕ} (w : ι → ℕ) (l : ι) :
    hom (φ := Unit) (s := s) w (w110935 w (X l)) (X l : MvPolynomial ι ℤ) = X (Sum.inl l) := by
  classical
  simp only [hom, w110935, support_X, Finset.sum_singleton, Finset.sup_singleton, coeff_X,
      Finsupp.weight_single,
    one_smul, tsub_self, Finsupp.single_zero, add_zero, Finsupp.mapDomain_single]
  rfl

theorem w611311 {ι κ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (n k : ℕ) (τ : ι → ℝ) (u : ℕ → ι)
    (ρ : κ → MvPolynomial ι (v608917 p)) (E : κ → ℕ) (x : w844196 Empty Unit s) :
    w307856 (s := s) p n k τ (fun i => i.elim) (w699046 u) x =
      w754248 p n (w126728 n k τ E ρ u) (Sum.map Empty.elim id x) := by
  rcases x with i | ⟨⟨j, f⟩, a⟩
  · exact i.elim
  · fin_cases a <;> simp [w307856, w754248, w126728, w913770, w699046, w592440]

theorem w855887 {ι : Type} (p : ℕ) [Fact p.Prime] (n : ℕ) (u : ℕ → ι) (g : ℕ → ℕ) (j : ℕ) :
    w951190 p n (w699046 u) (fun j _ => g j) j () = w171754 p n u g j () := by
  simp [w951190, w171754, w699046]

theorem w410303 {ι : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (n : ℕ) (g : ℕ → ℕ) (j : ℕ) :
    w179036 (ι := ι) (s := s) p n (fun j _ => g j) j () =
        w171754 p n (w829441 (ι := ι) s) g j () := by
  simp [w179036, w171754, w829441]

end w511561

open w511561 in
theorem w701852 : w511561 := by
  intro ι κ _ _ n s k hn hnk τ u g p _ ρ E hτ j hj hg A hA
  have hk : 1 ≤ k := le_trans hn hnk
  obtain ⟨h1, h2⟩ := w439130.E.w735106.w232583 w439130.E.w735106.w929246 w439130.E.w735106.w773171
    w439130.E.w735106.w613919 ι Empty Unit n s k hn hnk τ (fun i => i.elim) (w699046 u)
        (fun j _ => g j) p hτ j hj ()
    (by simpa [w699046] using hk) hg A hA
  rw [w855887] at h1 h2
  rw [w410303] at h2
  refine ⟨h1, ?_⟩
  have hr : w307856 (s := s) p n k τ (fun i => i.elim) (w699046 u) =
      w754248 p n (w126728 n k τ E ρ u) ∘ Sum.map Empty.elim id := funext (w611311 p n k τ u ρ E)
  have hinj : Function.Injective (Sum.map (Empty.elim : Empty → κ)
      (id : (Fin s × Unit) × Fin 2 → _)) :=
    Sum.map_injective.2 ⟨fun a => a.elim, Function.injective_id⟩
  rw [hr] at h2
  have hle := w044791 p (w080701.w702044 p) n (w439130.E.w735106.w093005 k)
      (w754248 p n (w126728 n k τ E ρ u)) hinj
  exact (mul_le_mul' (sup_le_sup_left hle _) le_rfl) h2
