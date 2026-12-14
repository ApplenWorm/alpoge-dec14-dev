import P.M24009
import P.M51036
import P.M24468
import P.M40003

set_option autoImplicit false
namespace w258468.w382974
open MvPolynomial hiding funext
open IntermediateField Set w258468.w338631
open Filter hiding map
open w341306.w618655 (w787591 w851393)
section
variable {ι ι' σ : Type} [Fintype ι] [Fintype ι'] [Fintype σ] {n s r m C N : ℕ} {y : ι → ℂ} {y' : ι' → ℂ}
theorem w223058 (h : ∀ t, w851393 n y t → w851393 n y' t) {P : MvPolynomial σ ℂ} (c : w201609 n y P) : w201609 n y' P := c.imp fun _ q => ⟨fun w => h _ (q.1 w), q.2⟩
theorem w650058 (h : ∀ t, w851393 n y t → w851393 n y' t) {η : Fin s ⊕ Fin r → ℂ} {f : ℂ} (c : w497977 n y η m f) : w497977 n y' η m f := by
  obtain ⟨a, η', q, χ, A, B, i, v, h1, h2, h3, h4, h5, w911673, h7⟩ := c
  exact ⟨a, η', q, χ, A, B, i, v, fun l => h _ (h1 l), fun o => ⟨h _ (h2 o).1, (h2 o).2⟩, h3, w223058 h h4, w223058 h h5, w223058 h w911673, h7⟩
theorem v481252 (grw : w258468.w659161) {L : Type} [Field L] [CharZero L] (y₀ : Fin 0 → L) (z : ι → L) (t : L) : w851393 n (Sum.elim y₀ z) t → w851393 n z t :=
  ((grw L _ (Sum.elim y₀ z) t).1 _ z (Equiv.emptySum _ _).toEmbedding n n le_rfl (funext (Sum.forall.2 ⟨fun i => i.elim0, fun _ => rfl⟩))).2.2.1
variable {F L : Type} [Field F] [Field L] [Algebra F L] (φ : L →+* ℂ)
theorem v385319 (wd : w341306.w618655.w903617) (grw : w258468.w659161) {x : σ → L} {t : L} (h : t ∈ adjoin F (range x)) : ∀ᶠ T : Finset F in atTop, ∀ᶠ n in atTop,
    ∀ (a : Fin n → F) (s : T ↪ Fin n), (∀ c, a (s c) = c) → w787591 n (Sum.elim (φ ∘ algebraMap F L ∘ a) (φ ∘ x)) (φ t) :=
  (w258468.w287215.w972899 h).mono fun T ⟨P, Q, p, q⟩ => ((wd _ P 0).2.1.and (wd _ Q 0).2.1).mono fun n w a s hs =>
    ((grw ℂ _ (φ ∘ w258468.w287215.w040329 T x) (φ t)).1 _ _ (s.sumMap (.refl _)) n n le_rfl (funext (Sum.forall.2 ⟨fun c => congrArg (φ ∘ algebraMap F L) (hs c), fun _ => rfl⟩))).2.1
      ⟨φ (aeval (w258468.w287215.w040329 T x) P), (_root_.map_ne_zero φ).2 p, ⟨P, w.1, (comp_aeval_apply _ φ.toIntAlgHom P).symm⟩, Q, w.2,
        (comp_aeval_apply _ φ.toIntAlgHom Q).symm.trans ((congrArg φ q).trans (map_mul φ _ _))⟩
theorem v122109 (w676138 : w803620.w846000) (w641148 : w803620.w710439) (w031609 : w258468.w435401) (w142557 : w258468.w332352) (w554610 : w258468.w229242) [CharZero F] [IsAlgClosed F] (y : ι → F) (e : ℕ → F)
    (w020604 : Algebra.IsAlgebraic (adjoin ℚ (range y ∪ range e)) F) (κ : Fin C → F) (ξ : Fin N → L) {η : Fin s ⊕ Fin r → ℂ} {f : Option (Fin r) → ℂ}
    (hy : w947202 m (φ ∘ algebraMap F L ∘ κ) (φ ∘ ξ) η f) (no : ∀ᶠ n in atTop, ∀ z, z = Sum.elim (φ ∘ algebraMap F L ∘ y) (pre (φ ∘ algebraMap F L ∘ e) n) →
      ¬ ((∃ A ≠ 0, w201609 n z A ∧ eval (fun l => f (some l) / f none) A = 0) ∨ ∃ o, w497977 n z η m (f o))) : ∃ x, φ ∘ x = η ∧ GT.w909576 F (adjoin F (range x)) := by
  obtain ⟨w575353, m0, w085608, hη, hf⟩ := hy
  obtain ⟨W, χ, η, f, rfl, rfl, w513421, hχ⟩ := w763651 φ κ ξ (fun o => (hη o).2) hf
  have h1 : ∀ c, φ.comp (algebraMap F L) c = χ (algebraMap F W c) := fun c => by rw [hχ]; rfl
  have ind : AlgebraicIndependent F fun i => f (some i) / f none := algebraicIndependent_iff.2 fun A q => by_contra fun u =>
    ((((w142557 F L φ _ y).2 _).2 e w020604 A).and no).exists.elim fun n c =>
      c.2 _ rfl (.inl ⟨_, fun z => u (MvPolynomial.map_injective _ (RingHom.injective _) (z.trans (map_zero _).symm)), c.1, (w053718 χ h1 _ (fun i => (map_div₀ χ _ _).symm) A).2 q⟩)
  have gt : GT.w909576 F W := w181515 w676138 w641148 w513421 (fun o => v784864 χ (Sum.forall.2 ⟨fun i => ⟨algebraMap F _ (κ i), (h1 _).symm⟩, fun i => ⟨⟨_, subset_adjoin F _ ⟨i, rfl⟩⟩, rfl⟩⟩) (hη o).1)
    ((_root_.map_ne_zero χ).1 w085608) ind m0 fun fg D w357546 o => by_contra fun q => by
      obtain ⟨n, hn, c⟩ := ((w554610 F W χ _ y s r η m (f o) _ w513421 w020604 (w031609 F W fg _ _ D w357546 inferInstance m m0 _ q)).and no).exists
      subst hχ
      exact c _ rfl (.inr ⟨o, hn⟩)
  refine ⟨W.val ∘ η, by rw [hχ]; rfl, ?_⟩
  rw [show adjoin F (range (W.val ∘ η)) = W by rw [range_comp, ← adjoin_map, w513421, ← AlgHom.fieldRange_eq_map, fieldRange_val]]
  exact gt
end

theorem w822974 (wd : w341306.w618655.w903617) (tr : w341306.w618655.v518328) (w676138 : w803620.w846000) (w641148 : w803620.w710439) (w136255 : w803620.w978068) (w961677 : w803620.v006515) (grw : w258468.w659161) (w031609 : w258468.w435401) (w142557 : w258468.w332352)
    (w554610 : w258468.w229242) : w258468.w846573 := by
  intro m C N s r e ξ η f
  by_contra no
  replace no := not_exists.1 no
  obtain ⟨Ω, F, L, _, _, _, _, _, _, _, _, _, _, φ, e₀, κ, ξ, he, -, rfl, -, w020604, w170434⟩ := tow (Fin.elim0 : Fin 0 → ℂ) e ξ
  obtain ⟨e, rfl, w020604⟩ : ∃ e' : ℕ → F, φ ∘ algebraMap F L ∘ e' = e ∧ Algebra.IsAlgebraic (adjoin ℚ (range κ ∪ range e')) F := ⟨_, he, w020604⟩
  have fg : (⊤ : IntermediateField F L).FG := by
    rw [← w170434]
    exact fg_adjoin_of_finite (finite_range ξ)
  choose x hx gt using fun i => v122109 φ w676138 w641148 w031609 w142557 w554610 κ e w020604 (v345744 C e i) ξ (η := η i) (f := f i) (m := m) (by_contra fun q => no i ⟨i, le_rfl, .inl q⟩)
    ((eventually_ge_atTop i).mono fun n l z q c => no n ⟨i, l, .inr (by
      subst q
      exact c.imp (fun ⟨A, a, b, d⟩ => ⟨A, a, w223058 (v481252 grw _ _) b, d⟩) fun ⟨o, b⟩ => .inl ⟨o, w650058 (v481252 grw _ _) b⟩)⟩)
  obtain ⟨i, j, ne, eq, h⟩ := fin x (w136255 F L fg) gt fun W => w961677 F L W fg
  obtain ⟨T, hT⟩ := (eventually_all.2 fun o => (v385319 φ wd grw (eq.ge (subset_adjoin F _ (mem_range_self o)))).and (v385319 φ wd grw (eq.le (subset_adjoin F _ (mem_range_self o))))).exists
  have al : ∀ c : F, ∀ᶠ n in atTop, w851393 n (pre (φ ∘ algebraMap F L ∘ e) n) (φ (algebraMap F L c)) := fun c =>
    (((grw F _ κ c).2 e).2 (w020604.isAlgebraic c)).mono fun n q => ((tr _ F ℂ (φ.comp (algebraMap F L)) 0 n 0 (pre e n)).1 c).2 (v481252 grw _ _ _ q)
  have h' : ∀ᶠ n in atTop, η i = η j ∨ ∃ P, w201609 n (pre (φ ∘ algebraMap F L ∘ e) n) P ∧ eval (η i) P = 0 ∧ eval (η j) P ≠ 0 := by
    rcases h with h | ⟨P, a, b⟩
    · exact .of_forall fun _ => .inl (by rw [← hx, ← hx, h])
    · have ev := fun i => w053718 φ (ψ := φ.comp (algebraMap F L)) (fun _ => rfl) (x i) (z := η i) (fun o => (congrFun (hx i) o).symm) P
      exact (((w142557 F L φ _ κ).2 _).2 e w020604 P).mono fun n c => .inr ⟨_, w223058 (v481252 grw _ _) c, (ev i).2 a, mt (ev j).1 b⟩
  obtain ⟨n, ⟨⟨li, w526082⟩, w864910, hn⟩, q, a0, w592850⟩ := ((((eventually_ge_atTop i).and (eventually_ge_atTop j)).and ((eventually_ge_atTop T.card).and h')).and
    ((eventually_all.2 fun o => (hT o).1.and (hT o).2).and ((al 0).and ((eventually_all_finset T).2 fun c _ => al c)))).exists
  obtain ⟨a, t, p, u⟩ := w258468.w287215.v758983 T w864910
  refine no n ⟨i, li, .inr (.inr (.inr ⟨j, w526082, ne, ⟨φ ∘ algebraMap F L ∘ a, fun l => ?_, fun o => ?_⟩, hn⟩))⟩
  · show w851393 n _ (φ (algebraMap F L (a l)))
    exact (u l).elim (fun z => by rw [z]; exact a0) (w592850 _)
  · rw [← hx i, ← hx j]
    exact ⟨(q o).1 a t p, (q o).2 a t p⟩
end w258468.w382974
