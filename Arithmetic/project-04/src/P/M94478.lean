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

theorem w778425 (A : M.Sub Unit) : (w264436 fun _ : Unit => A) = A :=
  v747052.Sub.ext fun x => (w380618 _ x).trans ⟨fun h => h (), fun h _ => h⟩

theorem w982592 {W W' : Type} [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W'] (f : W →ₗ[K] W')
    {ι κ : Type} [Fintype ι] (t : Matrix κ ι K) :
    v089970 W' t ∘ₗ f.compLeft ι = f.compLeft κ ∘ₗ v089970 W t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [w830422, map_sum]

def v785806.v716249 (f : M.W →ₗ[K] N.W)
    (mem : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), A.1.map (f.compLeft ι) ∈ N.D ι)
    (rel : ∀ (ι : Type) [Fintype ι] (A B : M.Sub ι), B ≤ A → N.rel ⟨_, mem ι A⟩ ⟨_, mem ι B⟩ ≤ M.rel A B) :
    v785806 M N where
  app ι _ := ⟨fun A => ⟨_, mem ι A⟩, fun _ _ h => Submodule.map_mono h⟩
  w107827 A B := Subtype.ext (Submodule.map_sup _ _ _)
  w169061 t A := Subtype.ext <| by
    change (A.1.map _).map _ = (A.1.map _).map _
    rw [← Submodule.map_comp, ← Submodule.map_comp, w982592]
  w994276 {ι} _ A B h := by
    rw [← w322504.w462199 h, ← w322504.w462199 (M := N) (Submodule.map_mono h)]
    exact ENNReal.toReal_mono (w322504.w306537 _ _) (rel ι A B h)
  w696044 ι _ := Subtype.ext (Submodule.map_bot _)

section w599178
variable {κ κ' : Type} [Fintype κ] [Fintype κ']

omit [Fintype κ] in
theorem w253545 {A B : M.Sub κ} {ι : Type} {S T : Submodule K (ι → A.1 ⧸ B.1.comap A.1.subtype)} :
    v747052.w542747 A B S ≤ v747052.w542747 A B T ↔ S ≤ T := by
  refine ⟨fun h q hq => ?_, fun h x ⟨hx, hS⟩ => ⟨hx, h hS⟩⟩
  choose y hy using fun i => Submodule.Quotient.mk_surjective _ (q i)
  obtain rfl : q = fun i => Submodule.Quotient.mk (y i) := funext fun i => (hy i).symm
  exact (h (show (fun p : ι × κ => (y p.1).1 p.2) ∈ v747052.w542747 A B S from ⟨fun i => (y i).2, hq⟩)).2

theorem w277702 {A B : M.Sub κ} (h : B ≤ A) {ι : Type} {x : ι × κ → M.W} :
    x ∈ v747052.w542747 A B (⊥ : Submodule K (ι → _)) ↔ ∀ i, (fun k => x (i, k)) ∈ B.1 := by
  constructor
  · rintro ⟨hx, h0⟩ i
    exact (Submodule.Quotient.mk_eq_zero (B.1.comap A.1.subtype)).1 (congrFun (show _ = 0 from h0) i)
  · exact fun hx => ⟨fun i => h (hx i), funext fun i => (Submodule.Quotient.mk_eq_zero _).2 (hx i)⟩

open Classical in
def w264314 (ι : Type) (t : Matrix κ' κ K) : Matrix (ι × κ') (ι × κ) K :=
  fun p q => if q.1 = p.1 then t p.2 q.2 else 0
omit [Fintype κ'] in
theorem w641706 {ι : Type} [Fintype ι] (t : Matrix κ' κ K) (x : ι × κ → M.W) (i : ι) :
    (fun k => v089970 M.W (w264314 ι t) x (i, k)) = v089970 M.W t fun k => x (i, k) := by
  funext k
  rw [w830422, Fintype.sum_prod_type, Finset.sum_eq_single i (fun j _ hj => by simp [w264314, hj]) (by simp)]
  simp [w830422, w264314]

theorem w252271 {A B : M.Sub κ} {P Q : M.Sub κ'} (hBA : B ≤ A) (hQP : Q ≤ P) (t : Matrix κ' κ K)
    (hA : A.map t ≤ P) (hB : B.map t ≤ Q) :
    ∃ ρ : v785806 (M.tow961244.v728589 A B hBA (w322504.w306537 _ _)) (M.tow961244.v728589 P Q hQP (w322504.w306537 _ _)),
      ∀ (T) (x : Unit × κ' → M.W), x ∈ v747052.w542747 P Q (ρ.app Unit T).1 ↔
        ∃ y ∈ v747052.w542747 A B T.1, ((fun k => x ((), k)) - v089970 M.W t fun k => y ((), k)) ∈ Q.1 := by
  let g : A.1 →ₗ[K] P.1 := ((v089970 M.W t).domRestrict A.1).codRestrict P.1 fun a => hA ⟨a.1, a.2, rfl⟩
  let f : (A.1 ⧸ B.1.comap A.1.subtype) →ₗ[K] (P.1 ⧸ Q.1.comap P.1.subtype) :=
    Submodule.mapQ _ _ g fun a ha => hB ⟨a.1, ha, rfl⟩
  have key : ∀ (ι : Type) [Fintype ι] (T : Submodule K (ι → A.1 ⧸ B.1.comap A.1.subtype)),
      v747052.w542747 P Q (T.map (f.compLeft ι)) = (v747052.w542747 A B T).map (v089970 M.W (w264314 ι t)) ⊔ v747052.w542747 P Q ⊥ := by
    intro ι _ T
    refine le_antisymm ?_ (sup_le ?_ (w253545.2 bot_le))
    · rintro x ⟨hx, q, hq, e⟩
      choose y hy using fun i => Submodule.Quotient.mk_surjective _ (q i)
      obtain rfl : q = fun i => Submodule.Quotient.mk (y i) := funext fun i => (hy i).symm
      refine Submodule.mem_sup.2 ⟨_, ⟨fun p => (y p.1).1 p.2, ⟨fun i => (y i).2, hq⟩, rfl⟩,
        x - v089970 M.W (w264314 ι t) fun p => (y p.1).1 p.2, (w277702 hQP).2 fun i => ?_, add_sub_cancel _ _⟩
      have := (Submodule.Quotient.eq _).1 (show Submodule.Quotient.mk _ = Submodule.Quotient.mk (g (y i)) from
        (congrFun e i).symm)
      have e' := w641706 t (fun p => (y p.1).1 p.2) i
      change ((fun k => x (i, k)) - fun k => v089970 M.W (w264314 ι t) (fun p => (y p.1).1 p.2) (i, k)) ∈ Q.1
      rw [e']
      exact this
    · rintro _ ⟨y, ⟨hy, hT⟩, rfl⟩
      refine ⟨fun i => w641706 t y i ▸ hA ⟨_, hy i, rfl⟩, _, hT, funext fun i => ?_⟩
      exact congrArg Submodule.Quotient.mk (Subtype.ext (w641706 t y i).symm)
  have mem : ∀ (ι : Type) [Fintype ι] (T : (M.tow961244.v728589 A B hBA (w322504.w306537 _ _)).Sub ι),
      T.1.map (f.compLeft ι) ∈ (M.tow961244.v728589 P Q hQP (w322504.w306537 _ _)).D ι := fun ι _ T => by
    have := M.sup_mem (M.map_mem (w264314 ι t) T.2) ((v747052.v728589 P Q hQP).bot_mem ι)
    exact (congrArg (· ∈ M.D (ι × κ')) (key ι T.1)).mpr this
  refine ⟨v785806.v716249 f mem fun ι _ T T' _ => ?_, fun T x => ?_⟩
  · let O : M.Sub (ι × κ') := ⟨v747052.w542747 P Q ⊥, (v747052.v728589 P Q hQP).bot_mem ι⟩
    have := (M.w650781 _ _ O).trans (M.w112482 (w264314 ι t) ⟨v747052.w542747 A B T.1, T.2⟩ ⟨v747052.w542747 A B T'.1, T'.2⟩)
    refine le_of_eq_of_le ?_ this
    exact congrArg₂ M.rel (Subtype.ext (key ι T.1)) (Subtype.ext (key ι T'.1))
  · refine (iff_of_eq (congrArg (x ∈ ·) (key Unit T.1))).trans ⟨fun hx => ?_, fun ⟨y, hy, hx⟩ => ?_⟩
    · obtain ⟨_, ⟨y, hy, rfl⟩, c, hc, rfl⟩ := Submodule.mem_sup.1 hx
      refine ⟨y, hy, ?_⟩
      rw [← w641706]
      convert (w277702 hQP).1 hc () using 1
      funext k
      simp
    · refine Submodule.mem_sup.2 ⟨_, ⟨y, hy, rfl⟩, x - v089970 M.W (w264314 Unit t) y,
        (w277702 hQP).2 fun i => ?_, add_sub_cancel _ _⟩
      rw [← w641706] at hx
      exact hx
end w599178

end w357961.w904492
