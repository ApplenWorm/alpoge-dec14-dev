import P.M93542

set_option autoImplicit false
noncomputable section
namespace w228282.C
open Matrix Complex w810138 Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ} {𝔲 : Sub r}

theorem w156774 (D : v974137 g r M 𝔲) {σ : ℂ ≃+* ℂ} {p p' : w300491 (g + r)} (h : F.v089376 (w982834 g r) (co M) σ p p') :
    F.v089376 (w982834 g r) D.θ σ p p' := by
  obtain ⟨N, hN⟩ := w995024 D
  refine ⟨h.1, h.2.1, ?_⟩
  rw [show (fun i => σ (D.θ p i)) = v454453 D.α fun i => σ (co M p i) from funext fun i => by
    simp only [v974137.θ, v454453, map_finsuppProd, map_pow]]
  exact w225183 hN h.2.2
theorem w189693 (cl : w473844) {c : ℝ} {𝒯 : Finset (Finset (w529675 g M))} (hg : w767388 g M c 𝒯) {𝔥 : Lie (g + r)} {T : w300491 (g + r)}
    (a : w668408 𝔥 T) {x : w247873 g r M → ℂ} (o : w932892 𝒯 x) (h : ∀ n P, P.IsHomogeneous n → Over F.w340002 P →
      (∀ y ∈ v460018 𝔥 T, eval (co M y) P = 0) → eval x P = 0) : ∃ y ∈ v460018 𝔥 T, w478944 (co M y) x := by
  obtain ⟨-, -, d, im⟩ := cl g r M c 𝒯 hg 𝔥 T a
  refine im x o fun n P hP z => ?_
  have := d n P hP z
  clear hP z
  induction this using Submodule.span_induction with
  | mem Q q => exact h n Q q.1 q.2.1 q.2.2
  | zero => exact map_zero _
  | add _ _ _ _ a b => rw [map_add, a, b, add_zero]
  | smul t _ _ a => rw [smul_eval, a, mul_zero]

variable (G : w486896) (l : w326116)
include G l
theorem w573963 {V W : Set (w300491 (g + r))} (h : W ⊆ w982834 g r) (s : V ⊆ w059429 (w457624 g r M) W) :
    w059429 (w457624 g r M) V ⊆ w059429 (w457624 g r M) W := by
  rintro _ ⟨γ, a, x, b, rfl⟩
  obtain ⟨δ, c, y, d, rfl⟩ := s b
  exact ⟨γ * δ, mul_mem a c, y, d, (w963817 G l (w822929 l c) (w822929 l a) (h d)).symm⟩
theorem w695619 {𝔥 : Lie (g + r)} {T p : w300491 (g + r)} (a : w668408 𝔥 T) (h : p ∈ w059429 (w457624 g r M) (v460018 𝔥 T)) :
    ∃ w643958, (w668408 w643958 p ∧ v460018 w643958 p ⊆ w059429 (w457624 g r M) (v460018 𝔥 T)) ∧ ∀ 𝔲, v482476 g 𝔲 ≤ 𝔥 → v482476 g 𝔲 ≤ w643958 := by
  obtain ⟨γ, hγ, x, hx, rfl⟩ := h
  obtain ⟨w643958, c⟩ := w648601 G γ 𝔥
  obtain ⟨-, u, t⟩ := w120770 G l (w822929 l hγ) c
  refine ⟨w643958, ⟨(t x hx.1).2.1 (a.w784722.1 hx), ?_⟩, u⟩
  rw [← (t x hx.1).2.2.1, a.w898133 (a.w784722.1 hx)]
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨γ, hγ, y, hy, rfl⟩

theorem w579370 (w747348 : w971503) (good : w101002) (w841755 : w701186) (w391106 : w183430) (gc : w475022) (w481204 : w775030) (cl : w473844) (w914363 : w665054) : w289549 := by
  refine fun g => w143928.mono (good g) fun M _ ⟨c, 𝒯, hg⟩ r 𝔲 D => ?_
  have b := w841755 g r M c 𝒯 hg
  obtain ⟨d0, q, -⟩ := w914363 g r M c 𝒯 hg 𝔲 D
  obtain ⟨w087246, w105579, w358612⟩ := q F.w340002
  have key : ∀ 𝔥 T, w668408 𝔥 T → v482476 g 𝔲 ≤ 𝔥 → F.w989219 (w982834 g r) D.w357546 (w059429 (w457624 g r M) (v460018 𝔥 T)) ∧
      F.dim (w982834 g r) D.w357546 (w059429 (w457624 g r M) (v460018 𝔥 T)) + Module.finrank ℚ 𝔲 = w457948 𝔥 T := fun 𝔥 T a u => by
    obtain ⟨x, hx, e, s⟩ := (cl g r M c 𝒯 hg 𝔥 T a).2.1
    have e1 : w059429 (w457624 g r M) (v460018 𝔥 T) = F.v807956 (w982834 g r) (co M) F.w340002 x := by
      refine Set.Subset.antisymm ?_ fun y hy => ?_
      · rintro _ ⟨γ, hγ, y, hy, rfl⟩
        exact ⟨w893910 G l (w822929 l hγ) hy.1, fun f m z =>
          (w858241 m (((b.mem γ).1 hγ).2 y hy.1)).2 ((s hy).2 f m z)⟩
      · obtain ⟨z, hz, p⟩ := w189693 cl hg a (b.off y hy.1) fun n P h o z => hy.2 _ ⟨n, P, h, o, rfl⟩ (z x hx)
        obtain ⟨γ, hγ, e⟩ := b.sep z hz.1 y hy.1 p
        exact ⟨γ, hγ, z, hz, e⟩
    have st : ∀ y ∈ w059429 (w457624 g r M) (v460018 𝔥 T), v460018 (v482476 g 𝔲) y ⊆ w059429 (w457624 g r M) (v460018 𝔥 T) := fun y hy =>
      let ⟨_, h, h'⟩ := w695619 G l a hy
      (w208748 (h' 𝔲 u) y).trans h.2
    have e2 : w059429 (w457624 g r M) (v460018 𝔥 T) = D.v807956 F.w340002 x := Set.Subset.antisymm
      (fun y hy => ⟨(e1.le hy).1, fun f m => (e1.le hy).2 f (w087246 m)⟩)
      (w540491 ((w105579 _).2 ⟨e1 ▸ w434812 _ _ _ _, st⟩) (w884074 _ hx))
    rw [← e, (w358612 x hx.1).2.2.2 (e1 ▸ st x (w884074 _ hx)), e2, (w358612 x hx.1).2.2.1 inferInstance]
    exact ⟨((G.f.w508321 _ _ _ _ _ D.model).2 d0 _ inferInstance x hx.1).1, rfl⟩
  have w109143 := fun T h => ((l.w556812 g r).2.2 T h).2.2.2.2.2 𝔲 D.symm
  refine ⟨⟨?_, ?_, fun p hp => ⟨⟨⟨_, p, (w109143 p hp).1, le_sup_right, rfl⟩, w884074 _ (w529582 _ hp)⟩, ?_⟩,
    fun σ hσ p hp => ?_, fun N => ?_⟩, fun 𝔥 T a u => (key 𝔥 T a u).2⟩
  · obtain ⟨𝔭, T, a, e, h⟩ := w870592 G l (g := g) (r := r)
    refine ⟨𝔭, T, a, fun A m => h A ((w109143 T a.1).2.1.2.1 A m), ?_⟩
    rw [e]
    refine Set.Subset.antisymm (fun _ => w884074 _) ?_
    rintro _ ⟨γ, hγ, y, hy, rfl⟩
    exact w893910 G l (w822929 l hγ) hy
  · rintro _ ⟨𝔥, T, a, u, rfl⟩
    exact ⟨(key 𝔥 T a u).1, w833989 G w747348 hg b w481204 D fun y hy => (w695619 G l a hy).imp fun _ h => h.1⟩
  · rintro _ ⟨⟨𝔥, T, a, u, rfl⟩, m⟩
    obtain ⟨w643958, h, h'⟩ := w695619 G l a m
    exact w573963 G l (fun _ h => h.1) ((w208748 (sup_le (h.1.w731507 l) (h' 𝔲 u)) p).trans h.2)
  · obtain ⟨p', u, mk, co⟩ := gc g r M hg.w441847.1 hg.w670872 σ hσ p hp
    exact ⟨p', w156774 D co, Nat.add_right_cancel ((key _ p' (w109143 p' mk.tgt).1 le_sup_right).2.trans
      ((w391106 g r σ p p' u 𝔲 mk D.symm).1.trans (key _ p (w109143 p hp).1 le_sup_right).2.symm))⟩
  · obtain ⟨𝒩, f, w610743⟩ := (l.w269173 g r).2.1 c N hg.red.1
    obtain ⟨s, hs⟩ := b.fin
    refine ((s.finite_toSet.image2 (fun (γ : w467740 (g + r)) 𝔥 => w059429 (w457624 g r M) (v089970 γ⁻¹.1 '' {x | w668408 𝔥 x})) f)).subset ?_
    rintro _ ⟨-, 𝔥, T, a, z, rfl⟩
    obtain ⟨γ, hγ, red⟩ := (l.w176739 g r).2.2.2.2.2.2 c hg.red.2 T a.1
    obtain ⟨w643958, w391106⟩ := w648601 G γ 𝔥
    obtain ⟨t1, -, t⟩ := w120770 G l hγ w391106
    obtain ⟨δ, hδ, i, m⟩ := (hs γ hγ).2
    have a' := (t T a.1).2.1 a
    refine ⟨δ, hδ, w643958, (w610743 _ _ red (t1 N z)).1 a', ?_⟩
    dsimp only
    rw [show {x | w668408 w643958 x} = v089970 γ.1 '' v460018 𝔥 T from (t T a.1).2.2.1 ▸ Set.ext fun x => a'.w784722.symm, Set.image_image,
      Set.image_congr fun x (h : x ∈ v460018 𝔥 T) => (w963817 G l hγ (w208700 l i) h.1).symm]
    refine Set.Subset.antisymm (w573963 G l (fun _ h => h.1) ?_) (w573963 G l ?_ fun y hy =>
      ⟨_, inv_mem m, _, ⟨y, hy, rfl⟩, (w303234 G l (w822929 l m) hy.1).symm⟩) <;> rintro _ ⟨y, hy, rfl⟩
    exacts [⟨_, m, y, hy, rfl⟩, w893910 G l (w822929 l m) hy.1]

theorem w896224 (w747348 : w971503) (good : w101002) (w841755 : w701186) (gc : w475022) (cl : w473844) : w188776 := by
  refine fun g => w143928.mono (w228282.w143928.v873474 (good g) (good (g + g))) ?_
  rintro M - ⟨⟨c, 𝒯, hg⟩, c₂, w111452, hg₂⟩ r 𝔮 𝔟 w271382 w200115 a a' sl ha hw ha'
  have b := w841755 g r M c 𝒯 hg
  obtain ⟨𝔥, w707706⟩ := (l.w055765 g r g r).2.2.2 𝔮 𝔟 w271382 ha.2.1 sl.le.1 sl.le.2.1 sl.le.2.2.1
  have a₂ := (w707706 _).2 ⟨a, a', rfl, ha, ha', hw⟩
  obtain ⟨π₁, π₂, hπ, w592866⟩ := (w747348 g r).2 g r M
  let 𝒜 : Set (MvPolynomial (w247873 g r M × w247873 g r M) ℂ) := {P | (Over F.w340002 P ∧ ∃ n, P.IsHomogeneous n) ∧
    ∀ x y, w668408 𝔮 x → w668408 w271382 y → y ∈ v460018 𝔟 x → eval (fun k => co M x k.1 * co M y k.2) P = 0}
  have pp : ∀ P ∈ 𝒜, ∀ {x x' y y' : w247873 g r M → ℂ}, w478944 x x' → w478944 y y' → eval (fun k => x k.1 * y k.2) P = 0 →
      eval (fun k => x' k.1 * y' k.2) P = 0 := by
    rintro P ⟨⟨-, n, hP⟩, -⟩ x _ y _ ⟨s, -, rfl⟩ ⟨t, -, rfl⟩ e
    rw [← mul_eq_zero_of_right ((s * t) ^ n) e, ← w145791 hP]
    congr 2
    exact funext fun k => mul_mul_mul_comm _ _ _ _
  have key : ∀ p ∈ w982834 g r, ∀ p' ∈ w982834 g r, (∀ P ∈ 𝒜, eval (fun k => co M p k.1 * co M p' k.2) P = 0) →
      ∃ γ ∈ w457624 g r M, ∃ γ' ∈ w457624 g r M, w668408 𝔮 (v089970 γ.1 p) ∧ w668408 w271382 (v089970 γ'.1 p') ∧
        v089970 γ'.1 p' ∈ v460018 𝔟 (v089970 γ.1 p) := fun p hp p' hp' h => by
    obtain ⟨z, hz, s, s0, e⟩ := w189693 cl hg₂ a₂ ((w841755 _ _ M c₂ w111452 hg₂).off _ (((l.w055765 g r g r).1 p p').1.2 ⟨hp, hp'⟩))
      fun n P hP o z => by
        rw [funext (hπ p hp p' hp')]
        refine (eval_rename (fun k => (π₁ k, π₂ k)) (fun k => co M p k.1 * co M p' k.2) P).symm.trans
          (h _ ⟨⟨w807427 o _, n, hP.rename_isHomogeneous⟩,
          fun x y a1 a2 a3 => (eval_rename _ _ P).trans ?_⟩)
        have := z _ (a₂.w784722.2 ((w707706 _).2 ⟨x, y, rfl, a1, a2, a3⟩))
        rwa [funext (hπ x a1.1 y a2.1)] at this
    obtain ⟨x, y, rfl, a1, a2, a3⟩ := (w707706 z).1 (a₂.w784722.1 hz)
    have e1 : ∀ k k', k.1 = none ∨ k'.1 = none → co M p k * co M p' k' = s * (co M x k * co M y k') := fun k k' h => by
      obtain ⟨i, rfl, rfl⟩ := w592866 k k' h
      rw [← hπ p hp p' hp', ← hπ x a1.1 y a2.1, e]; rfl
    obtain ⟨u, hu⟩ := (b.off p hp).2 none
    obtain ⟨u', hu'⟩ := (b.off p' hp').2 none
    have n0 := right_ne_zero_of_mul ((e1 (none, u) (none, u') (.inl rfl)).symm.trans_ne (mul_ne_zero hu hu'))
    obtain ⟨γ, hγ, e2⟩ := b.sep p hp x a1.1 (w203803 ⟨_, div_ne_zero (mul_ne_zero s0 (right_ne_zero_of_mul n0)) hu',
      funext fun k => by rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu', e1 k (none, u') (.inr rfl)]; ring⟩)
    obtain ⟨γ', hγ', w694113⟩ := b.sep p' hp' y a2.1 (w203803 ⟨_, div_ne_zero (mul_ne_zero s0 (left_ne_zero_of_mul n0)) hu,
      funext fun k => by
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu, mul_comm, e1 (none, u) k (.inl rfl)]; ring⟩)
    exact ⟨γ, hγ, γ', hγ', e2 ▸ a1, w694113 ▸ a2, e2 ▸ w694113 ▸ a3⟩
  constructor
  · intro 𝔲 D D₁ u c₀ i
    refine (G.f.w948529 _ (w921498 _ _)).2.1 _ ((Set.countable_iUnion (ι := w467740 (g + r)) (t := fun δ =>
      (fun y => D₁.θ y i / D₁.θ y c₀) '' {y | w668408 𝔮 (v089970 δ.1 a) ∧ y ∈ v460018 𝔟 (v089970 δ.1 a) ∧ w668408 w271382 y})
      fun δ => Set.Subsingleton.countable ?_).mono ?_)
    · rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
      exact w909157 ((D₁.sep y' hy'.2.2.1 y hy.2.2.1).2 (w884074 _
        ((l.w536013 g r 𝔮 𝔟 w271382 𝔲 w200115 _ y' sl u hy'.1 hy'.2.1 hy'.2.2).2.2.le ⟨hy.2.1, hy'.2.2.w784722.2 hy.2.2⟩))) _ _
    rintro _ ⟨σ, fx, rfl⟩
    have w733864 : ∀ t ∈ F.w340002, σ t = t := fun t h => fx t ((le_sup_left : F.w340002 ≤ _) h)
    obtain ⟨p, -, -, c1⟩ := gc g r M hg.w441847.1 hg.w670872 σ (w733864 _ (w005768 hg.w441847.1)) a ha.1
    obtain ⟨p', -, -, c2⟩ := gc g r M hg.w441847.1 hg.w670872 σ (w733864 _ (w005768 hg.w441847.1)) a' ha'.1
    obtain ⟨γ, hγ, γ', hγ', a1, a2, a3⟩ := key p c1.2.1 p' c2.2.1 fun P m => pp P m c1.2.2 c2.2.2 (by
      have := congrArg σ (m.2 a a' ha ha' hw)
      simp only [eval_eq, map_sum, map_mul, map_prod, map_pow, map_zero, w733864 _ (m.1.1 _)] at this ⊢
      exact this)
    obtain ⟨δ, hδ, x, hx, e⟩ := (D.sep a ha.1 _ a1.1).1 (w864450 (w864450 (w147385 (D.v164908 ha.1) fx)
      (w156774 D c1).2.2) (D.w626171 G l hγ c1.2.1))
    have w674330 := w822929 l hδ
    have w := w208748 u _ (((w120770 G l w674330 ((l.w207139 g r _ ((l.w051665 g r).2.2.1 δ w674330).1).2.1 𝔲)).2.2 a ha.1).2.2.1.le
      ⟨x, hx, e.symm⟩)
    refine Set.mem_iUnion.2 ⟨δ, _, ⟨⟨w893910 G l w674330 ha.1, ha.2.1, ?_⟩, ⟨a3.1, ?_⟩, a2⟩, ?_⟩
    · simpa using sub_mem a1.2.2 (w819045 sl.le.1 w.2)
    · simpa using add_mem a3.2 w.2
    · rw [map_div₀]
      exact w909157 (w864450 (w156774 D₁ c2).2.2 (D₁.w626171 G l hγ' c2.2.1)) _ _
  · obtain ⟨𝒬, s, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset 𝒜).1
      (IsNoetherian.noetherian (Ideal.span 𝒜))
    refine ⟨𝒬, fun P h => (s h).1, fun p hp p' hp' => ⟨fun h => key p hp p' hp' fun P m =>
      (Ideal.span_le (I := RingHom.ker (eval _))).2 h (e.le (Submodule.subset_span m)), ?_⟩⟩
    rintro ⟨γ, hγ, γ', hγ', a1, a2, a3⟩ P h
    exact pp P (s h) (w203803 (((b.mem γ).1 hγ).2 p hp)) (w203803 (((b.mem γ').1 hγ').2 p' hp')) ((s h).2 _ _ a1 a2 a3)

end w228282.C
