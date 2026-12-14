module
public import P.M66984
public import P.M60539
public import P.M38654
public import P.M18542

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w904492
variable {K : Type} [Field K] {M N P : w322504.{0} K}

theorem w778425 (A : M.Sub Unit) : (w264436 fun _ : Unit => A) = A := by
  refine (iInf_unique _).trans (v747052.Sub.ext fun x => v747052.Sub.v205885.trans (Iff.of_eq ?_))
  exact congrArg (· ∈ A.1) (funext fun _ => (w830422 _ _ _).trans (by simp))

theorem w982592 {W W' : Type} [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W'] (f : W →ₗ[K] W')
    {ι κ : Type} [Fintype ι] (t : Matrix κ ι K) :
    v089970 W' t ∘ₗ f.compLeft ι = f.compLeft κ ∘ₗ v089970 W t :=
  LinearMap.ext fun x => funext fun k => by simp [w830422, map_sum]

def v785806.v716249 (f : M.W →ₗ[K] N.W)
    (mem : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), A.1.map (f.compLeft ι) ∈ N.D ι)
    (rel : ∀ (ι : Type) [Fintype ι] (A B : M.Sub ι), B ≤ A → N.rel ⟨_, mem ι A⟩ ⟨_, mem ι B⟩ ≤ M.rel A B) :
    v785806 M N where
  app ι _ := ⟨fun A => ⟨_, mem ι A⟩, fun _ _ h => Submodule.map_mono h⟩
  w107827 A B := Subtype.ext <| by
    change Submodule.map _ (A ⊔ B).1 = (_ ⊔ _ : N.Sub _).1
    rw [v747052.Sub.v836936, v747052.Sub.v836936, Submodule.map_sup]
    rfl
  w169061 t A := Subtype.ext <| by
    refine (Submodule.map_comp _ _ _).symm.trans ?_
    rw [← w982592, Submodule.map_comp]
    rfl
  w994276 {ι} _ A B h := by
    rw [← w322504.w462199 h, ← w322504.w462199 (Submodule.map_mono h)]
    exact ENNReal.toReal_mono (w322504.w306537 _ _) (rel ι A B h)
  w696044 ι _ := Subtype.ext <| by
    change Submodule.map _ (⊥ : M.Sub ι).1 = (⊥ : N.Sub ι).1
    rw [v747052.Sub.v254729, v747052.Sub.v254729, Submodule.map_bot]

section w599178
variable {κ κ' : Type} [Fintype κ] [Fintype κ']

omit [Fintype κ] in
theorem w253545 {A B : M.Sub κ} {ι : Type} {S T : Submodule K (ι → A.1 ⧸ B.1.comap A.1.subtype)} :
    v747052.w542747 A B S ≤ v747052.w542747 A B T ↔ S ≤ T := by
  refine ⟨fun h s hs => ?_, fun h _ ⟨hA, hS⟩ => ⟨hA, h hS⟩⟩
  choose v w573381 using fun i => Submodule.Quotient.mk_surjective _ (s i)
  obtain rfl : (fun i => Submodule.Quotient.mk (v i)) = s := funext w573381
  exact (h (x := fun p => (v p.1).1 p.2) ⟨fun i => (v i).2, hs⟩).2

theorem w277702 {A B : M.Sub κ} (h : B ≤ A) {ι : Type} {x : ι × κ → M.W} :
    x ∈ v747052.w542747 A B (⊥ : Submodule K (ι → _)) ↔ ∀ i, (fun k => x (i, k)) ∈ B.1 := by
  refine ⟨fun ⟨_, h0⟩ i => (Submodule.Quotient.mk_eq_zero (B.1.comap A.1.subtype)).1 (congrFun ((Submodule.mem_bot K).1 h0) i),
    fun hB => ⟨fun i => v747052.Sub.v186788.1 h (hB i), (Submodule.mem_bot K).2 (funext fun i => ?_)⟩⟩
  exact (Submodule.Quotient.mk_eq_zero (B.1.comap A.1.subtype)).2 (hB i)

open Classical in
def w264314 (ι : Type) (t : Matrix κ' κ K) : Matrix (ι × κ') (ι × κ) K :=
  fun p q => if q.1 = p.1 then t p.2 q.2 else 0
omit [Fintype κ'] in
theorem w641706 {ι : Type} [Fintype ι] (t : Matrix κ' κ K) (x : ι × κ → M.W) (i : ι) :
    (fun k => v089970 M.W (w264314 ι t) x (i, k)) = v089970 M.W t fun k => x (i, k) := by
  funext k
  simp only [w830422, w264314, Fintype.sum_prod_type, ite_smul, zero_smul]
  exact (Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)).trans (by simp)

private def w606387 {A B : M.Sub κ} {P Q : M.Sub κ'} (hBA : B ≤ A) (hQP : Q ≤ P) (t : Matrix κ' κ K)
    (hA : A.map t ≤ P) (hB : B.map t ≤ Q) :
    (M.tow961244.v728589 A B hBA (w322504.w306537 _ _)).W →ₗ[K] (M.tow961244.v728589 P Q hQP (w322504.w306537 _ _)).W :=
  Submodule.mapQ _ _ ((v089970 M.W t).restrict fun _ hx => v747052.Sub.v186788.1 hA (v747052.Sub.v501117.2 ⟨_, hx, rfl⟩))
    fun _ hx => v747052.Sub.v186788.1 hB (v747052.Sub.v501117.2 ⟨_, hx, rfl⟩)

theorem w252271 {A B : M.Sub κ} {P Q : M.Sub κ'} (hBA : B ≤ A) (hQP : Q ≤ P) (t : Matrix κ' κ K)
    (hA : A.map t ≤ P) (hB : B.map t ≤ Q) :
    ∃ ρ : v785806 (M.tow961244.v728589 A B hBA (w322504.w306537 _ _)) (M.tow961244.v728589 P Q hQP (w322504.w306537 _ _)),
      ∀ (T) (x : Unit × κ' → M.W), x ∈ v747052.w542747 P Q (ρ.app Unit T).1 ↔
        ∃ y ∈ v747052.w542747 A B T.1, ((fun k => x ((), k)) - v089970 M.W t fun k => y ((), k)) ∈ Q.1 := by
  set F := w606387 hBA hQP t hA hB
  have key : ∀ (ι : Type) (S : Submodule K (ι → _)) (x : ι × κ' → M.W), x ∈ v747052.w542747 P Q (S.map (F.compLeft ι)) ↔
      ∃ y ∈ v747052.w542747 A B S, ∀ i, ((fun k => x (i, k)) - v089970 M.W t fun k => y (i, k)) ∈ Q.1 := by
    refine fun ι S x => ⟨fun ⟨hx, s, hs, he⟩ => ?_, fun ⟨y, ⟨hy, hs⟩, hxy⟩ => ?_⟩
    · choose v w573381 using fun i => Submodule.Quotient.mk_surjective _ (s i)
      obtain rfl : (fun i => Submodule.Quotient.mk (v i)) = s := funext w573381
      exact ⟨fun p => (v p.1).1 p.2, ⟨fun i => (v i).2, hs⟩,
        fun i => (Submodule.Quotient.eq (Q.1.comap P.1.subtype)).1 (congrFun he i).symm⟩
    · have hx : ∀ i, (fun k => x (i, k)) ∈ P.1 := fun i => by
        simpa using P.1.add_mem (v747052.Sub.v186788.1 hQP (hxy i)) (v747052.Sub.v186788.1 hA (v747052.Sub.v501117.2 ⟨_, hy i, rfl⟩))
      exact ⟨hx, _, hs, funext fun i => ((Submodule.Quotient.eq (Q.1.comap P.1.subtype)).2 (hxy i)).symm⟩
  have eq : ∀ (ι : Type) [Fintype ι] (S : (M.tow961244.v728589 A B hBA (w322504.w306537 _ _)).Sub ι),
      v747052.w542747 P Q (S.1.map (F.compLeft ι)) = ((w961244.lift S).map (w264314 ι t) ⊔ Q.w581994 ι).1 := by
    intro ι _ S
    ext x
    have e : ∀ y i, (fun k => (x - v089970 M.W (w264314 ι t) y) (i, k)) = (fun k => x (i, k)) - v089970 M.W t fun k => y (i, k) :=
      fun y i => by rw [← w641706]; rfl
    rw [key, v747052.Sub.v836936, Submodule.mem_sup]
    refine ⟨fun ⟨y, hy, hxy⟩ => ⟨_, v747052.Sub.v501117.2 ⟨y, hy, rfl⟩, _, v747052.Sub.w538399.2 fun i => e y i ▸ hxy i,
      add_sub_cancel _ _⟩, fun ⟨_, hz, q, hq, hx⟩ => ?_⟩
    obtain ⟨y, hy, rfl⟩ := v747052.Sub.v501117.1 hz
    exact ⟨y, hy, fun i => e y i ▸ (eq_sub_of_add_eq' hx ▸ v747052.Sub.w538399.1 hq i)⟩
  refine ⟨v785806.v716249 F (fun ι _ S => (congrArg (· ∈ M.D (ι × κ')) (eq ι S)).mpr (Subtype.prop _)) fun ι _ S T _ => ?_,
    fun T x => (key Unit _ x).trans (exists_congr fun _ => and_congr_right fun _ => Unique.forall_iff)⟩
  rw [w961244.w425326]
  calc _ = M.rel ((w961244.lift S).map (w264314 ι t) ⊔ Q.w581994 ι) ((w961244.lift T).map (w264314 ι t) ⊔ Q.w581994 ι) :=
        congrArg₂ _ (Subtype.ext (eq ι S)) (Subtype.ext (eq ι T))
    _ ≤ _ := (M.w650781 _ _ _).trans (M.w112482 _ _ _)
end w599178

end w357961.w904492
