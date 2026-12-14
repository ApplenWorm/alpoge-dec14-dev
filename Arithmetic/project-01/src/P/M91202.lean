import P.M16345
import P.M32958
import P.M68793
import P.M84434
import P.M69150
import P.M41485
import P.M00298
import P.M09421
import P.M99055
import P.M46532
import P.M10796

namespace w293838

open CategoryTheory AlgebraicGeometry MonObj NumberField IntermediateField Height Module Matrix w807688 w595962
  v531393 w325710

def w539110 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (b n : ℕ) : ℕ :=
  (b + 1) * v531393.v487260 b n (w385343 b n (w072227 e C b))

def v918386 : Prop := w731238 ∧ ∀ e C, (w313156.w299671 e C → v849713 (w582285 e C) ∧
  v502029 (w026530 e C) ∧ v028199 (w539110 e C) ∧ v954533 fun T => w417359 T e C) ∧
    (Computable e → Computable₂ C →
      Computable (w582285 e C) ∧ Computable₂ (w026530 e C) ∧ Computable₂ (w539110 e C))

variable {K : w186652} {A B : w864268 K} {b n m g : ℕ}

abbrev w864268.w944370 {F : Type} [Field F] (A : w864268 F) : w589644 F :=
  ⟨A.X, A.grp, A.proper, A.integral⟩

abbrev w893533 (A : w589644 K) : w864268 K := ⟨.mk A.X, A.proper, A.integral⟩

theorem w032898 {w} : A.w966096 w ↔ w807688.w966096 A.w944370 w :=
  w599636.w032898 (A := w599636.w893533 A.w944370)

theorem w921658 [NumberField K] {δ : 𝓞 K} : A.w085875 b δ ↔ w595962.w085875 b (δ : K) A.w944370 :=
  w599636.w921658 (A := w599636.w893533 A.w944370)

theorem w892896 {o Z} : A.w848504 o Z ↔ ∃ c : w595962.w874488 A.X (Fin m),
    c.w375031 (0 : w207321 A.w944370).v207258 o ∧
      ∀ y, (∃ P : w207321 A.w944370, c.w375031 P.v207258 y) ↔ y ≠ 0 ∧ y ∈ Z :=
  ⟨fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩,
    fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩⟩

theorem w848718 (h : w926949 A.w944370 B.w944370) : Nonempty (A.toGrp ≅ B.toGrp) :=
  w599636.w848718 (A := w599636.w893533 A.w944370) (B := w599636.w893533 B.w944370) h

theorem w295239 {o} {Z : Set (Fin m → _)} (h : A.w848504 o Z) (h' : B.w848504 o Z) :
    w926949 A.w944370 B.w944370 :=
  have ⟨c, o₁, h⟩ := w892896.1 h
  have ⟨c', o₂, h'⟩ := w892896.1 h'
  w297701 c c' (fun y => (h y).trans (h' y).symm) o₁ o₂

theorem w938932 (f : A.toGrp ≅ B.toGrp) : A.v931964 = B.v931964 := by
  have e : A.X.left ≅ B.X.left := (Over.forget _).mapIso ((Grp.forget _).mapIso f)
  unfold w864268.v931964
  rw [IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph]

theorem w793706 (f : A.toGrp ≅ B.toGrp) {w} (h : A.w966096 w) : B.w966096 w := by
  intro p _ e s n P h₁ h₂ h₃ h₄
  have k := h p e s n (P ≫ f.inv.hom.hom) h₁ h₂ h₃ (by rw [← MonObj.pow_comp, h₄, MonObj.one_comp])
  have i : f.inv.hom.hom ≫ f.hom.hom.hom = 𝟙 _ := ((Grp.forget _).mapIso f).inv_hom_id
  have j : (P ≫ f.inv.hom.hom).left ≫ f.hom.hom.hom.left = P.left := by
    rw [← Over.comp_left, Category.assoc, i, Category.comp_id]
  rw [← j, ← Category.assoc, k]

theorem w807485.w998697 {X : Type} {v : X → v864631} {x : v107705 X}
    (h : w595962.w807485 (x.1.map v, x.2.map (·.map (Prod.map v id))) A.w944370) : w807485 v x A :=
  w892896.2 (h.2.2.imp fun _ => And.imp_right fun k y => (k y).trans (by simp [Function.comp_def]))

theorem w480640 [NumberField K] {X : Type} {v : X → v864631} {l : v107705 X → Prop} {δ : 𝓞 K}
    (sound : ∀ x, l x → ∃ A : w589644 K, w595962.w085875 b (δ : K) A ∧ w807485 v x (w893533 A))
    (complete : ∀ A : w589644 K, w595962.w085875 b (δ : K) A → ∃ x, l x ∧ w807485 v x (w893533 A)) :
    (∀ x, l x → ∃ A : w864268 K, w807485 v x A) ∧
      ∀ A : w864268 K, A.w085875 b δ ↔ ∃ x, l x ∧ w807485 v x A := by
  refine ⟨fun x hx => (sound x hx).elim fun A k => ⟨_, k.2⟩, fun A => ⟨fun k => complete _ (w921658.1 k), ?_⟩⟩
  rintro ⟨x, hx, p⟩
  obtain ⟨B, k, q⟩ := sound x hx
  obtain ⟨f⟩ := w848718 (w295239 q p)
  replace k := (w921658 (A := w893533 B)).2 k
  exact ⟨w938932 f ▸ k.1, fun w hw => w793706 f (k.2 w hw)⟩

theorem w395860 : w731238 := by
  obtain ⟨h₁, -, h₂⟩ := w599636.w395860
  refine ⟨fun K _ => ⟨⟨⟨_, (integralBasis K).reindex (Fintype.equivFin _), fun i k j =>
    ((RingOfIntegers.basis K).reindex (Fintype.equivFin _)).repr ((RingOfIntegers.basis K).reindex (Fintype.equivFin _) i *
      (RingOfIntegers.basis K).reindex (Fintype.equivFin _) j) k, fun i j => ?_⟩, (h₁ K).1.2⟩, fun A => ?_⟩,
    fun g => ⟨(h₂ g).1, ?_, ?_, fun n n₀ => ?_⟩⟩
  · have := congrArg (algebraMap _ K) (((RingOfIntegers.basis K).reindex (Fintype.equivFin _)).sum_repr
      ((RingOfIntegers.basis K).reindex (Fintype.equivFin _) i * (RingOfIntegers.basis K).reindex (Fintype.equivFin _) j))
    simpa only [map_sum, map_zsmul, map_mul, Basis.reindex_apply, integralBasis_apply] using this.symm
  · obtain ⟨a, b, c, -⟩ := (h₁ K).2 (w599636.w893533 A.w944370)
    exact ⟨a, b, c, fun B => ⟨fun m o Z h h' => w848718 (w295239 h h'),
      fun b δ f k => ⟨w938932 f ▸ k.1, fun w hw => w793706 f (k.2 w hw)⟩⟩⟩
  · obtain ⟨K, _, A, h⟩ := (h₂ g).2.1
    exact ⟨K, ‹_›, w893533 A.w944370, h⟩
  · obtain ⟨K, _, A, w, d, h⟩ := w809027 _ g.succ_ne_zero
    exact ⟨K, ‹_›, w893533 A, d, w, mt w032898.1 h⟩
  · obtain ⟨K, _, A, h⟩ := (h₂ g).2.2 n n₀
    exact ⟨K, ‹_›, w893533 A.w944370, h⟩

theorem w156680 {Φ : ∀ {n}, _ → _ → ℕ → Part (Finset (w363232 n))} (h : ∀ (K : w870640) [NumberField K] n
    (β : Basis (Fin n) ℚ K) T, w839453 β T → ∀ δ b, δ ≠ 0 → IsIntegral ℤ (v994059 β δ) → ∃ out ∈ Φ T δ b,
      (∀ x ∈ out, ∃ A : w589644 K, w595962.w085875 b (v994059 β δ) A ∧ w595962.w807485 (x.v377247 β) A) ∧
        ∀ A : w589644 K, w595962.w085875 b (v994059 β δ) A → ∃ x ∈ out, w595962.w807485 (x.v377247 β) A) :
    v954533 Φ := fun K n β T δ b table δ₀ => by
  have := Module.Finite.of_basis β
  have : NumberField K := {}
  have e₁ : (fun v => (β.equivFun.symm v : v864631)) = v994059 β := funext fun v => by
    rw [v994059, Basis.equivFun_symm_apply]
  have e₂ : v994059 β (β.equivFun δ) = (δ : K) := by rw [← e₁]; simp only [LinearEquiv.symm_apply_apply]
  obtain ⟨out, mem, sound, complete⟩ := h K n β T table _ b
    (β.equivFun.map_ne_zero_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 δ₀))
    (e₂ ▸ δ.isIntegral_coe.map K.val.toRingHom.toIntAlgHom)
  rw [e₂] at sound complete
  rw [e₁]
  exact ⟨out, mem, w480640 (fun x hx => (sound x hx).imp fun _ => And.imp_right .w998697)
    fun A k => (complete A k).imp fun _ => And.imp_right .w998697⟩

attribute [local irreducible] Computable v531393.v487260 w385343 in
theorem w562623 : v918386 := by
  refine ⟨w395860, fun e C => ⟨fun h => ⟨fun K _ A => w879058 h K (w523715.w893533 A.w944370),
    fun g d F _ _ A hg hd => (w810441 e C h g d).v900834 F A.w944370 hd hg, fun b n K _ d D => ?_,
    w156680 (w578490 e C h)⟩,
    fun he hC => ⟨w761112 he hC, w980719 he hC, ?_⟩⟩⟩
  · have h := (w124117 e C h b n _ le_rfl).classes
    unfold w539110
    generalize v531393.v487260 _ _ _ = H at h ⊢
    choose l hl hl' using fun g : Fin (b + 1) => w599636.w982893
      (r := fun A B : w864268 K => Nonempty (A.toGrp ≅ B.toGrp)) (fun _ _ ⟨f⟩ => ⟨f.symm⟩)
      H (p := fun A => A.v931964 = g ∧ A.w085875 b n.factorial) fun f hf =>
        (h g g.is_le K (fun i => (f i).w944370) d D (fun i => (hf i).1) fun i => ((w599636.w564551
          (A := w599636.w893533 (f i).w944370)).1 (hf i).2).2).imp fun _ => Exists.imp fun _ k =>
            ⟨k.1, w848718 k.2⟩
    refine ⟨(List.ofFn l).flatten, ?_, fun A good => (hl' ⟨_, Nat.lt_succ_of_le good.1⟩ A ⟨rfl, good⟩).imp fun B k =>
      ⟨List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨_, rfl⟩, k.1⟩, k.2⟩⟩
    rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
    exact (Finset.sum_le_card_nsmul _ _ _ fun g _ => hl g).trans_eq (by simp)
  · have E := (w475071 (w652980 he)
      (w451781 he hC (w652980 he))).comp (.fst (α := ℕ) (β := ℕ))
    exact w823596.w686899.mul (w823596.w686899.add .fst (.const 1)) (w041307 .fst (w012552 .fst E .snd) .snd)

theorem w539924 {r : ℕ} (h : w916453 (¬ · ∣ r)) : w846726 r := fun K _ A w hw good =>
  (v790910.w153490 w).elim fun E => (h K A.w944370 w ⟨E.p, E.e, E.above⟩
    (fun d => hw (by simpa [w385141] using (w093269 ⟨E.p, E.e, E.above⟩ r).2 d)) (w032898.1 good)).imp fun _ => and_assoc.2

theorem w951752 {L b} (h : w937766 L b) : w604030 L b := fun α δ d o => by
  have : NumberField ℚ⟮α⟯ :=
    have := adjoin.finiteDimensional ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic α).isIntegral
    {}
  have i := δ.isIntegral_coe.map ℚ⟮α⟯.val.toRingHom.toIntAlgHom
  obtain ⟨sound, complete⟩ := h.1 α (δ : ℚ⟮α⟯) d (δ : ℚ⟮α⟯).2 (by simpa using o) i
  have code {x} {A : w589644 ℚ⟮α⟯} (k : w595962.w807485 x A) : w807485 id x (w893533 A) := .w998697 (by simpa using k)
  refine and_assoc.1 ⟨w480640 (fun x hx => (sound x hx).imp fun _ => And.imp_right code)
    fun A k => (complete A k).imp fun _ => And.imp_right code,
    (h.2 α (δ : ℚ⟮α⟯) d (δ : ℚ⟮α⟯).2 (by simpa using o) i).imp_of_mem fun hx hy k A p q => ?_⟩
  obtain ⟨B, -, p'⟩ := sound _ hx
  obtain ⟨B', -, q'⟩ := sound _ hy
  exact k A.w944370 B' (p'.w206666 (w295239 p (code p'))) q' (w295239 q (code q'))

end w293838
