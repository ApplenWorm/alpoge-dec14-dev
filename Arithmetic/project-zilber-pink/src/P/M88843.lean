import P.M42461
set_option autoImplicit false

noncomputable section
namespace w228282.G
open Matrix Complex w810138
open w810138.w994896 (w864701 L w744042 w902096 w447294 w101995 w792351 w306342 w654583 w684624 v054026 w871141 w646542 w091238 w545402 w862089 w335355 w353593 w943200 w488775 w603971 w184759 w911025)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {σ : ℂ ≃+* ℂ} {T T' : w300491 (g + r)} {u : ℕ → v460876 (g + r) ℤ}
variable {g₁ r₁ : ℕ}

def w585816 (r : ℕ) (n : Fin g → ℤ) : Fin (g + r) → ℤ := Fin.addCases n fun _ => 0
theorem w191332 (T : w300491 (g + r)) (y : w613553 (g + r) → ℚ) : v956908 T y = ∑' n, w994896.term T (fun i => (y i : ℂ)) (w585816 r n) := by
  refine tsum_congr fun n => ?_
  have : (fun j => Fin.addCases (fun i => (n i : ℂ)) (fun _ => 0) j + -(y (.inr j) : ℂ)) =
      w684624 (w585816 r n) - (fun i => (y i : ℂ)) ∘ .inr := by
    ext j; refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [w585816, w994896.w252276, sub_eq_add_neg]
  simp only [this, w994896.term]
  congr 1
  generalize w684624 (w585816 r n) - _ = w
  simp [dotProduct, sub_eq_add_neg, neg_div]
theorem w710752 (hT : T ∈ w982834 g r) (y : w613553 (g + r) → ℂ) : Summable fun n => ‖w994896.term T y (w585816 r n)‖ := by
  have : ∀ z n, w994896.w909488 T z (w585816 r n) = w994896.w909488 (v918804 T) (z ∘ Fin.castAdd r) n := fun z n => by
    simp [w994896.w909488, dotProduct, mulVec, Fin.sum_univ_add, w585816, v918804, w994896.w252276]
  simp only [w994896.w510315 hT.1, norm_mul, this]; exact (w994896.w483592 hT.2 _).mul_left _
def w732858 (g₁ r₁ g r : ℕ) : w613553 (g₁ + r₁) ⊕ w613553 (g + r) ≃ w613553 ((g₁ + g) + (r₁ + r)) :=
  (Equiv.sumSumSumComm _ _ _ _).trans ((w573246 g₁ r₁ g r).sumCongr (w573246 g₁ r₁ g r))
theorem w266914 {R : Type} [Zero R] (A : v460876 (g₁ + r₁) R) (B : v460876 (g + r) R) (p q) :
    w496204 A B (w732858 g₁ r₁ g r p) (w732858 g₁ r₁ g r q) = fromBlocks A 0 0 B p q := by
  change fromBlocks A 0 0 B ((w732858 g₁ r₁ g r).symm _) ((w732858 g₁ r₁ g r).symm _) = _
  simp
theorem w079992 (i) : w732858 g₁ r₁ g r (.inl (.inl i)) = .inl (w573246 g₁ r₁ g r (.inl i)) := rfl
theorem w787789 (i) : w732858 g₁ r₁ g r (.inl (.inr i)) = .inr (w573246 g₁ r₁ g r (.inl i)) := rfl
theorem w678194 (i) : w732858 g₁ r₁ g r (.inr (.inl i)) = .inl (w573246 g₁ r₁ g r (.inr i)) := rfl
theorem w347212 (i) : w732858 g₁ r₁ g r (.inr (.inr i)) = .inr (w573246 g₁ r₁ g r (.inr i)) := rfl
theorem w636874 {s : w300491 (g₁ + r₁)} (hs : s ∈ w982834 g₁ r₁) (hT : T ∈ w982834 g r) (y : w613553 ((g₁ + g) + (r₁ + r)) → ℚ) :
    v956908 (w228578 s T) y = v956908 s (fun i => y (w732858 g₁ r₁ g r (.inl i))) * v956908 T fun i => y (w732858 g₁ r₁ g r (.inr i)) := by
  rw [w191332, w191332, w191332, tsum_mul_tsum_of_summable_norm (w710752 hs _) (w710752 hT _),
    ← (Fin.appendEquiv g₁ g).tsum_eq]
  refine tsum_congr fun n => ?_
  have e1 : ∀ i, w585816 (r₁ + r) (Fin.appendEquiv g₁ g n) (w573246 g₁ r₁ g r (.inl i)) = w585816 r₁ n.1 i := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [w585816, w573246]
  have e2 : ∀ i, w585816 (r₁ + r) (Fin.appendEquiv g₁ g n) (w573246 g₁ r₁ g r (.inr i)) = w585816 r n.2 i := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [w585816, w573246]
  simp only [w994896.term, ← w994896.w958366, dotProduct, mulVec, ← (w573246 g₁ r₁ g r).sum_comp, Fintype.sum_sum_type, w228578,
    reindex_apply, submatrix_apply, Equiv.symm_apply_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add, Pi.sub_apply, w994896.w252276,
    Function.comp, e1, e2, w079992, w787789, w678194, w347212]
  congr 1; ring
theorem w782003 {N : ℕ} {A A' : v460876 (g₁ + r₁) ℤ} {B B' : v460876 (g + r) ℤ} (h : w217070 N A A') (h' : w217070 N B B') :
    w217070 N (w496204 A B) (w496204 A' B') := fun p q => by
  obtain ⟨p | p, rfl⟩ := (w732858 g₁ r₁ g r).surjective p <;> obtain ⟨q | q, rfl⟩ := (w732858 g₁ r₁ g r).surjective q <;>
    rw [Matrix.sub_apply, w266914, w266914]
  exacts [h p q, by simp, by simp, h' p q]
theorem w517059 (A : v460876 (g₁ + r₁) ℤ) (B : v460876 (g + r) ℤ) :
    w496204 A B = (fromBlocks A 0 0 B).submatrix (w732858 g₁ r₁ g r).symm (w732858 g₁ r₁ g r).symm := rfl
theorem w069672 (A A' : v460876 (g₁ + r₁) ℤ) (B B' : v460876 (g + r) ℤ) : w496204 A B * w496204 A' B' = w496204 (A * A') (B * B') := by
  rw [w517059, w517059, w517059, submatrix_mul_equiv, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
theorem w340565 (A : v460876 (g₁ + r₁) ℤ) (B : v460876 (g + r) ℤ) : (w496204 A B)ᵀ = w496204 Aᵀ Bᵀ := by simp [w496204, fromBlocks_transpose]
theorem w108827 (k : ℤ) : k • J (Fin ((g₁ + g) + (r₁ + r))) ℤ = w496204 (k • J (Fin (g₁ + r₁)) ℤ) (k • J (Fin (g + r)) ℤ) := by
  ext p q
  obtain ⟨p, rfl⟩ := (w732858 g₁ r₁ g r).surjective p
  obtain ⟨q, rfl⟩ := (w732858 g₁ r₁ g r).surjective q
  rw [w266914]
  rcases p with (p | p) | (p | p) <;> rcases q with (q | q) | (q | q) <;>
    simp [J, w079992, w787789, w678194, w347212, one_apply, -zsmul_eq_mul]
theorem w617266 (l1 : v804937) (w021248 : w363719) (w747348 : w971503) (m : w219914 σ T T' u) {s s' : w300491 (g₁ + r₁)} {u₁ : ℕ → v460876 (g₁ + r₁) ℤ}
    (m₁ : w219914 σ s s' u₁) : w219914 σ (w228578 s T) (w228578 s' T') fun N => w496204 (u₁ N) (u N) := by
  have a := ((w021248 g₁ r₁ g r).1 s T).1.2 ⟨m₁.src, m.src⟩
  have b := ((w021248 g₁ r₁ g r).1 s' T').1.2 ⟨m₁.tgt, m.tgt⟩
  obtain ⟨κ, hκ, V⟩ := m.val
  obtain ⟨κ₁, hκ₁, V₁⟩ := m₁.val
  refine w666813 l1 w747348 a b (w691357 w747348 a b (fun N N' p q => w782003 (m₁.w555095 N N' p q) (m.w555095 N N' p q)) (fun N j => ?_)
    (fun N hN => ?_) ⟨κ₁ * κ, mul_ne_zero hκ₁ hκ, fun N N' p q y => ?_⟩)
  · have e1 : ∀ j, Sum.inr (Fin.natAdd (g₁ + g) (Fin.castAdd r j)) = w732858 g₁ r₁ g r (.inl (.inr (Fin.natAdd g₁ j))) :=
      fun j => by simp [w787789, w573246]
    have e2 : ∀ j, Sum.inr (Fin.natAdd (g₁ + g) (Fin.natAdd r₁ j)) = w732858 g₁ r₁ g r (.inr (.inr (Fin.natAdd g j))) :=
      fun j => by simp [w347212, w573246]
    ext x
    obtain ⟨x, rfl⟩ := (w732858 g₁ r₁ g r).surjective x
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [e1, w266914]; rcases x with x | x <;> simp [m₁.row, Pi.single_apply]
    · rw [e2, w266914]; rcases x with x | x <;> simp [m.row, Pi.single_apply]
  · obtain ⟨k, h1, h2⟩ := m.mul N hN
    obtain ⟨k₁, h3, h4⟩ := m₁.mul N hN
    refine ⟨k, h1, ?_⟩
    rw [w108827 k, ← one_smul ℤ (J (Fin ((g₁ + g) + (r₁ + r))) ℤ), w108827, one_smul, one_smul, w340565, w069672, w069672]
    exact w782003 (w545402.2 ((w545402.1 h4).trans (by
      rw [w994896.w105036, w994896.w105036, w994896.w873483 hN (h3.symm.trans h1)]))) h2
  · rw [w636874 m₁.src m.src, w636874 m₁.tgt m.tgt, map_mul, V₁ N N' p q fun i => y (w732858 g₁ r₁ g r (.inl i)),
      V N N' p q fun i => y (w732858 g₁ r₁ g r (.inr i)), mul_mul_mul_comm]
    congr 3 <;> ext i <;>
      simp only [mulVec, dotProduct, ← (w732858 g₁ r₁ g r).sum_comp, w266914, Fintype.sum_sum_type (α₁ := w613553 (g₁ + r₁)),
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero, zero_add]
theorem w873988 (l1 : v804937) (w079641 : v972529) (w066881 : w867821) (w894543 : w907858) (w021248 : w363719) (w747348 : w971503) : w445206 := by
  refine fun g r => ⟨fun σ T T' u m => ⟨?_, fun σ' T'' u' m' => w666813 l1 w747348 m.src m'.tgt ?_,
    fun _ _ _ _ _ m₁ => w617266 l1 w021248 w747348 m m₁, fun _ D => w194068 l1 w894543 w747348 m D⟩,
    fun γ a b _ hT => w112256 l1 w079641 w066881 w894543 w747348 γ a b hT⟩
  · obtain ⟨W, a, b⟩ := (w382937 w747348 m).v308409 (w335355 l1 m.pure.tgt)
    refine ⟨_, w284002 l1 w747348 m.tgt m.src a, fun N hN => w829479.1 (w545402.2 ?_)⟩
    rw [w842098, w790310, map_mul, (b N hN).1, w624511, submatrix_one_equiv, map_one]
  · simp only [w842098]
    exact ⟨(w382937 w747348 m).am.trans (w382937 w747348 m').am, fun N j => (((w382937 w747348 m').row N).mul _ j).trans ((w382937 w747348 m).row N j)⟩

end w228282.G
