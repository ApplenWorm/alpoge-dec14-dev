import P.M91112
import P.M52826
import P.M29818

set_option autoImplicit false
noncomputable section
namespace w259781
open IntermediateField E291425 w955610 w803620 GT Set
open Classical in
def v665522 (Ω : Type) {R ι : Type} [Field Ω] [Field R] [Algebra Ω R] (J : Set ι) (x : ι → R) : w236054 Ω R := fun _ _ _ _ e O => if ∀ i, w932892 J O.valuation (e i ∘ x) then 1 else 0
def w714109 (q : ∀ (Ω R ι : Type) [Field Ω] [Field R] [Algebra Ω R] [Fintype ι], Set ι → (ι → R) → Prop) : Prop :=
  w046856 fun Ω R _ _ _ => ∀ (ι : Type) [Fintype ι] (J : Set ι) (x : ι → R), (∃ j ∈ J, x j ≠ 0) → w074876 Ω J x → q Ω R ι J x
def w442677 : Prop := w317678 fun Ω R _ _ _ _ _ D => ∀ (ι : Type) [Fintype ι] (J : Set ι) (x : ι → R), ∀ m > 0, ∀ g, v795747 D J x m ![1] g ↔ w141995 D (v665522 Ω J x).v122109 m (fun _ => 1) g
def w097244 : Prop := w714109 fun Ω R _ _ _ _ _ J x => ∀ n y (D : Fin n → Derivation Ω R R), w067722 y D → w269095 D (v665522 Ω J x).v122109
def w307827 : Prop := w317678 fun Ω R _ _ _ n _ D => ∀ (ι : Type) [Fintype ι] (J : Set ι) (x : ι → R), (∃ j ∈ J, x j ≠ 0) → ∀ m > 0, ∀ g, w141995 D (v665522 Ω J x).v122109 m (fun _ => 1) g → w345036 D m g →
  ∃ (U : Finset (Fin n → R)) (T : Finset Ω), ∀ O : ValuationSubring R, ∃ u ∈ U, O.valuation g ≤ w803620.ht (fun c : T => algebraMap Ω R c) O * O.valuation (w527511 D u) ^ m ∧
    ((∀ c ∈ T, algebraMap Ω R c ∈ O) → w932892 J O.valuation x → ∀ j, O.valuation (u j) = 1)
def w777587 : Prop := w714109 fun Ω R _ _ _ _ _ J x => ∀ [Algebra w848704.w687479 Ω] [Algebra w848704.w687479 R] [IsScalarTower w848704.w687479 Ω R] q (t : Fin q → Ω) n y (D : Fin n → Derivation Ω R R),
  v021549 w848704.w687479 Ω → IsTranscendenceBasis w848704.w687479 t → w067722 y D → v775441 Ω R → w911996 w848704.w687479 (v665522 Ω J x) t y D
def w773003 : Prop := w714109 fun Ω R ι _ _ _ _ J x => ∀ [Algebra w848704.w687479 Ω], v775441 Ω R → ∀ S : Finset Ω, ∃ (Ω₀ R₀ : Type) (_ : Field Ω₀) (_ : Field R₀) (_ : Algebra w848704.w687479 Ω₀)
  (_ : Algebra Ω₀ Ω) (_ : Algebra Ω₀ R₀) (_ : Algebra Ω₀ R) (_ : IsScalarTower w848704.w687479 Ω₀ Ω) (_ : IsScalarTower Ω₀ Ω R) (j : R₀ →ₐ[Ω₀] R) (x₀ : ι → R₀),
    v021549 w848704.w687479 Ω₀ ∧ (S : Set Ω) ⊆ range (algebraMap Ω₀ Ω) ∧ v810589 Ω j ∧ v775441 Ω₀ R₀ ∧ j ∘ x₀ = x ∧ w074876 Ω₀ J x₀
def w541041 : Prop := w714109 fun Ω R _ _ _ _ _ J x => Nonempty (w848704.w687479 →+* Ω) → v775441 Ω R → ∀ S : Finset Ω, ∃ (r : ℕ) (ψ : Fin r → R) (m c : ℕ) (T : Finset Ω), w450223 Ω ψ ∧
  ∀ (Λ L : Type) [Fintype Λ] [Field L] [Algebra Ω L] (e : Λ × Fin r → R →ₐ[Ω] L), v499093 e → w625077 fun F M _ _ _ => ∀ α : L →+* M, (∃ s ∈ S, Transcendental F (α (algebraMap Ω L s))) →
    (∀ v : w877358 F M, (∀ s ∈ S, v.w961495 (α (algebraMap Ω L s)) 0) → ∀ i, w932892 J v.val (α ∘ e i ∘ x)) → ∃ g ≠ (0 : M), ∀ (π : Equiv.Perm (Λ × Fin r)) (v : w877358 F M),
      v.w961495 (g * α (w059037 ψ (e ∘ π))) (m * v.w454797 (w107538 F M) + c * ∑ t ∈ T, min (v.v121985 (α (algebraMap Ω L t))) 0)
def w727246 : Prop := w625077 fun k E _ _ _ => w625077 fun F M _ _ _ => ∀ j : E →+* M, (∀ c, j (algebraMap k E c) ∈ range (algebraMap F M)) → adjoin F (range j) = ⊤ →
  w236986 F M ≤ w236986 k E ∧ ∀ a, v957260 F (j a) ≤ v957260 k a
def w303248 : Prop := w046856 fun k Ω _ _ _ => IsAlgClosed k → v021549 k Ω → ∃ (q : ℕ) (t : Fin q → Ω) (N : Fin q → Set Ω), (⋂ i, N i) ⊆ range (algebraMap k Ω) ∧ ∀ i,
  ∃ (F E : Type) (_ : Field F) (_ : IsAlgClosed F) (_ : CharZero F) (_ : Field E) (_ : Algebra F E) (_ : w030724 F E) (_ : Algebra Ω E),
    Transcendental F (algebraMap Ω E (t i)) ∧ range (algebraMap k Ω) ⊆ N i ∧ N i = algebraMap Ω E ⁻¹' range (algebraMap F E)
def v692232 {k E ι : Type} [Field k] [Field E] [Algebra k E] [Fintype ι] (U : Submodule k E) (J : Set ι) (y : ι → E) : Prop :=
  ∀ i, ∃ a : ι → E, (∀ j, a j ∈ U ∧ (j ∉ J → a j = 0)) ∧ y i = ∑ j, a j * y j
def w842685 : Prop := w625077 fun k E _ _ _ => ∀ (Y : Finset E) (C : ℕ), (∃ t ∈ Y, Transcendental k t) → ∃ U : Submodule k E, U.FG ∧ (∀ a ∈ U, IsIntegral (Algebra.adjoin k (Y : Set E)) a) ∧
  (∀ w, v957260 k w ≤ C → v542217 U w) ∧ ∀ (ι : Type) [Fintype ι] (J : Set ι) (y : ι → E), E291425.ht k y ≤ C → (∃ j ∈ J, y j ≠ 0) →
    (∀ v : w877358 k E, (∀ t ∈ Y, v.w961495 t 0) → w932892 J v.val y) → v692232 U J y
def w167156 : Prop := w625077 fun k E _ _ _ => ∀ (Ω L : Type) [Field Ω] [Field L] [Algebra Ω L] [Algebra Ω E] (Y : Finset L) (U : Submodule k E) (p : Finset L → L → E),
  adjoin Ω (Y : Set L) = ⊤ → U.FG → (∀ G, w300491 Ω G (p G) ∧ ∀ y ∈ Y, v542217 U (p G y)) → ∃ (F M : Type) (_ : Field F) (_ : IsAlgClosed F) (_ : CharZero F) (_ : Field M) (_ : Algebra F M)
    (_ : w030724 F M) (j : E →+* M) (α : L →+* M), j ⁻¹' range (algebraMap F M) = range (algebraMap k E) ∧ adjoin F (range j) = ⊤ ∧ (∀ c, α (algebraMap Ω L c) = j (algebraMap Ω E c)) ∧
      (∀ a, α a ∈ range (algebraMap F M) → ∃ G, p G a ∈ range (algebraMap k E)) ∧
      ∀ (ι : Type) [Fintype ι] (J : Set ι) (x : ι → L), (∀ G, v692232 U J (p G ∘ x)) → v692232 (Submodule.span F (j '' U)) J (α ∘ x)
def w007618 (Ω : Type) {R κ : Type} [Field Ω] [Field R] [Algebra Ω R] (y : κ → R) (Q : (κ → Ω) → Prop) : Prop := ∀ G : Finset R, ∃ p : R → Ω, w300491 Ω G p ∧ Q (p ∘ y)
def w956105 : Prop := w335149 fun Ω R L I _ _ _ _ _ _ _ e => ∀ (κ : Type) [Fintype κ] (y : κ → R) Q, w007618 Ω y Q → ∀ (G' : Finset L) (z : I), ∃ (q : I → R → Ω) (G : Finset R),
  (∀ i, Q (q i ∘ y)) ∧ ∀ p, w300491 Ω G p → ∃ p' : L → Ω, w300491 Ω G' p' ∧ ∀ i n, p' (e i (y n)) = Function.update q z p i (y n)
def w806123 (k Ω : Type) {R ι : Type} [Field k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] (x : ι → R) (Q : (ι → Ω) → Prop) : Prop :=
  ∃ (r : ℕ) (ψ : Fin r → R), w450223 Ω ψ ∧ w225957 k Ω R (Fin 4 × Fin r) fun L _ _ _ _ e => ∀ π : Equiv.Perm (Fin 4 × Fin r), ∃ G : Finset L,
    ∀ p : L → Ω, w300491 Ω G p → (∀ i, Q (p ∘ e i ∘ x)) → p (w059037 ψ (e ∘ π) / w059037 ψ e) ∈ range (algebraMap k Ω)
def w933439 : Prop := w988133 fun k Ω R _ _ _ _ _ _ => IsAlgClosed k → v021549 k Ω → v775441 Ω R → ∀ (ι β : Type) [Fintype ι] [Fintype β] (J : Set ι) (x : ι → R) (b : β → Ω),
  (∃ j ∈ J, x j ≠ 0) → w074876 Ω J x → w806123 k Ω x (Integral k b J)
def w338309 : Prop := w988133 fun k Ω R _ _ _ _ _ _ => v021549 Ω R → ∀ (ι : Type) [Fintype ι] (x : ι → R) Q, w007618 Ω x Q → v775441 Ω R ∧ (w806123 k Ω x Q → ∃ K : IntermediateField k R,
  K.FG ∧ v810589 Ω K.val ∧ ∀ a ∈ K, ∃ G : Finset R, ∀ p : R → Ω, w300491 Ω G p → Q (p ∘ x) → p a ∈ range (algebraMap k Ω))
theorem w421986 (w804753 : w933439) (w220534 : w338309) : w660845 := fun k Ω R _ _ _ _ _ _ _ _ c f ι β _ _ J x b h l d => by
  obtain ⟨g, H⟩ := w220534 k Ω R (let ⟨_, _, _, _, _, a, _⟩ := l; a.1) ι x _ d
  obtain ⟨K, a, e, q⟩ := H (w804753 k Ω R c f g ι β J x b h l)
  exact ⟨K, a, by simpa using e.1, e.2, q⟩
end w259781
