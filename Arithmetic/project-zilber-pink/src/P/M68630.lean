import P.M02356
import P.M75322
import P.M06784
import P.M92468
import P.M42011
import P.M38710
import P.M99826

section
set_option autoImplicit false
noncomputable section
namespace w228282.C
open Matrix Complex w810138 Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ} {𝔲 : Sub r}
variable (G : w486896) (l : w326116)
include G l
open w056784 (w054713 w541745)

theorem w950401 {w568087 : ℕ} (w747348 : w971503) (good : w928204 w568087) (w841755 : w701186) (w391106 : w183430) (gc : w475022) (w481204 : w775030) (cl : w473844) (w914363 : w665054) : w824166 w568087 := by
  refine fun g => w054713.mono (good g) fun M _ ⟨c, 𝒯, hg⟩ r 𝔲 D => ?_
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

end w228282.C
end
end

section
set_option autoImplicit false
noncomputable section
namespace w228282.C
open Matrix Complex w810138 Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ} {𝔲 : Sub r}
variable (G : w486896) (l : w326116)
include G l
open w056784 (w054713 w541745)

theorem w329639 {w568087 : ℕ} (w747348 : w971503) (good : w928204 w568087) (w841755 : w701186) (gc : w475022) (cl : w473844) : w977105 (w568087 + 1) := by
  refine fun g => w054713.mono (w054713.v873474 (good g).up (good (g + g)).v863677) ?_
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
end
end

section
set_option autoImplicit false
noncomputable section
namespace w228282.C
open Matrix Complex w810138 Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ}
open Finsupp (degree mapDomain linearCombination)
open w056784 (w054713 w541745)

theorem w586761 {w568087 : ℕ} (G : w486896) (l : w326116) (w747348 : w971503) (good : w928204 w568087) (w841755 : w701186) (cl : w473844) : w676879 w568087 := by
  refine fun g => w054713.mono (good g) fun M _ ⟨c₁, 𝒯, hg⟩ r 𝔲 w419095 => ?_
  classical
  have b := w841755 g r M c₁ 𝒯 hg
  obtain ⟨𝔭, T₀, a₀, e₀, -⟩ := w870592 G l (g := g) (r := r)
  have im := (cl g r M c₁ 𝒯 hg 𝔭 T₀ a₀).2.2.2
  rw [e₀] at im
  let φ : (w570889 r → ℤ) →ₗ[ℤ] (w354531 𝔲 → ℚ) := Fintype.linearCombination ℤ fun o v => v.1 o
  have hφ : ∀ a, a ∈ (LinearMap.ker φ).toAddSubgroup ↔ ∀ v ∈ w354531 𝔲, ∑ o, (a o : ℚ) * v o = 0 := fun a => by
    simp only [φ, Submodule.mem_toAddSubgroup, LinearMap.mem_ker, Fintype.linearCombination_apply, funext_iff,
      Finset.sum_apply, Pi.smul_apply, zsmul_eq_mul, Pi.zero_apply, Subtype.forall, Pi.mul_apply, Pi.intCast_apply]
  obtain ⟨t, ht⟩ := (Submodule.fg_iff_addSubgroup_fg _).1 (IsNoetherian.noetherian (LinearMap.ker φ))
  rw [← ht] at hφ
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ a ∈ t, ∀ o, (a o).natAbs ≤ K :=
    ⟨t.sup fun a => Finset.univ.sup fun o => (a o).natAbs, fun a h o =>
      (Finset.le_sup (f := fun o => (a o).natAbs) (Finset.mem_univ o)).trans
        (Finset.le_sup (f := fun a => Finset.univ.sup fun o => (a o).natAbs) h)⟩
  let A : Set (w247873 g r M →₀ ℕ) := {β | ∀ v ∈ w354531 𝔲, wt v β = ∑ o, ((K + 1 : ℕ) : ℚ) * v o}
  have dA : ∀ β ∈ A, degree β = Fintype.card (w570889 r) * (K + 1) := fun β h => by
    have := h 1 (.inl rfl)
    simp only [w667225, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    exact_mod_cast this
  have w314287 : 0 < Fintype.card (w570889 r) * (K + 1) := Nat.mul_pos Fintype.card_pos K.succ_pos
  generalize Fintype.card (w570889 r) * (K + 1) = N at dA w314287
  have := ((Finsupp.finite_of_degree_le N).subset fun β h => (dA β h).le).to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  obtain ⟨α, hα, w899098⟩ : ∃ α : Fin n → w247873 g r M →₀ ℕ, (∀ i, α i ∈ A) ∧ ∀ β ∈ A, ∃ i, α i = β :=
    ⟨fun i => e.symm i, fun i => (e.symm i).2, fun β h => ⟨e ⟨β, h⟩, by simp⟩⟩
  have dg := fun i => dA _ (hα i)
  have hom : ∀ i i', w843587 𝔲 (α i) (α i') := fun i i' => w700094.2 fun v h => (hα i v h).trans (hα i' v h).symm
  have up : ∀ o : w570889 r, Function.update (fun _ => K + 1) o K + Pi.single o 1 = fun _ => K + 1 := fun o =>
    funext fun o' => by by_cases h : o' = o <;> simp [h]
  choose i₀ h₀ using fun c => w899098 (v504839 c fun _ => K + 1) fun v _ => by rw [w547725, w129484]
  choose ι hι using fun c (k : w247873 g r M) => w899098 (v504839 c (Function.update (fun _ => K + 1) k.1 K) + Finsupp.single k 1)
    fun v _ => by rw [w547725, map_add, w129484, w749801, up]
  choose w530770 hp using fun c i => w899098 (v504839 c (w236842 (α i))) fun v h => by rw [← hα i v h, w547725, w129484, w547725]
  have w463762 : ∀ c β, β + degree β • α (i₀ c) = v504839 c (w236842 β) + linearCombination ℕ α (mapDomain (ι c) β) := fun c β => by
    induction β using Finsupp.induction_linear with
    | zero => simp
    | add a b h h' =>
      rw [Finsupp.mapDomain_add, map_add, map_add, map_add, map_add, add_nsmul, add_add_add_comm, h, h',
        add_add_add_comm]
    | single k m =>
      rw [Finsupp.mapDomain_single, Finsupp.linearCombination_single, hι, h₀, Finsupp.degree_single, w749801, w854069]
      conv_lhs => rw [← up k.1]
      simp only [map_add, w854069, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one]
      abel
  have lam : ∀ c, ∀ a ∈ AddSubgroup.closure (t : Set (w570889 r → ℤ)), ∃ (m : ℕ) (d : w570889 r → ℕ) (z : Fin n →₀ ℕ),
      (∀ o, (d o : ℤ) = m * (K + 1) + a o) ∧ v504839 c d = linearCombination ℕ α z := fun c a h => by
    have one : ∀ a ∈ AddSubgroup.closure (t : Set (w570889 r → ℤ)), (∀ o, (a o).natAbs ≤ K) → ∃ (m : ℕ) (d : w570889 r → ℕ)
        (z : Fin n →₀ ℕ), (∀ o, (d o : ℤ) = m * (K + 1) + a o) ∧ v504839 c d = linearCombination ℕ α z := fun a h h' => by
      have e : ∀ o, ((K + 1 + a o).toNat : ℤ) = K + 1 + a o := fun o => by have := h' o; omega
      obtain ⟨i, hi⟩ := w899098 (v504839 c fun o => (K + 1 + a o).toNat) fun v w573381 => by
        rw [w547725, w129484, ← add_zero (∑ o, ((K + 1 : ℕ) : ℚ) * v o), ← (hφ a).1 h v w573381, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun o _ => by rw [← Int.cast_natCast, e]; push_cast; ring
      exact ⟨1, fun o => (K + 1 + a o).toNat, Finsupp.single i 1, fun o => by rw [e]; simp, by simp [hi]⟩
    refine AddSubgroup.closure_induction'' (fun a h => ?_) (fun a h => ?_) ?_ (fun a a' _ _ h h' => ?_) h
    · exact one a (AddSubgroup.subset_closure h) (hK a h)
    · exact one _ (neg_mem (AddSubgroup.subset_closure h)) fun o => by simpa using hK a h o
    · exact ⟨0, 0, 0, by simp, by simp⟩
    · obtain ⟨m, d, z, h1, h2⟩ := h
      obtain ⟨m', d', z', w860464, h2'⟩ := h'
      exact ⟨m + m', d + d', z + z', fun o => by
        rw [Pi.add_apply, Pi.add_apply, Nat.cast_add, h1, w860464]; push_cast; ring, by rw [map_add, map_add, h2, h2']⟩
  have w469138 : ∀ {x : w247873 g r M → ℂ} {c}, (∀ o, x (o, c o) ≠ 0) → ∀ d, w097175 x (v504839 c d) ≠ 0 := fun h d => by
    rw [w099328]; exact Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (h o)
  have gen : ∀ T ∈ w982834 g r, ∀ s : Finset (w247873 g r M →₀ ℕ), (∀ β ∈ s, ∀ β' ∈ s, w843587 𝔲 β β') →
      ∃ (γ : w247873 g r M →₀ ℕ) (e : ℕ), (∀ k ∈ γ.support, co M T k ≠ 0) ∧
        ∀ β ∈ s, ∃ j : Fin e → Fin n, β + γ = ∑ l, α (j l) := fun T hT s hs => by
    choose c hc using (b.off T hT).2
    rcases s.eq_empty_or_nonempty with rfl | ⟨β₀, hβ₀⟩
    · exact ⟨0, 0, by simp, by simp⟩
    obtain ⟨n₀, d₀, hd⟩ : ∃ (n₀ : ℕ) (d₀ : w570889 r → ℕ), ∀ o, w236842 β₀ o + d₀ o = n₀ * (K + 1) :=
      ⟨Finset.univ.sup (w236842 β₀), fun o => _ - w236842 β₀ o, fun o => Nat.add_sub_cancel'
        ((Finset.le_sup (Finset.mem_univ o)).trans (Nat.le_mul_of_pos_right _ K.succ_pos))⟩
    have : ∀ β ∈ s, ∀ᶠ m : ℕ in atTop, ∃ z, β + (v504839 c d₀ + m • α (i₀ c)) = linearCombination ℕ α z := fun β hβ => by
      obtain ⟨m, d, z, h1, h2⟩ := lam c (fun o => (w236842 β o : ℤ) - w236842 β₀ o) ((hφ _).2 fun v w573381 => by
        have := w700094.1 (hs β hβ β₀ hβ₀) v w573381
        rw [w547725, w547725, ← sub_eq_zero, ← Finset.sum_sub_distrib] at this
        simpa only [Int.cast_sub, Int.cast_natCast, sub_mul] using this)
      refine (eventually_ge_atTop (degree β + m)).mono fun m' h => ?_
      obtain ⟨m'', rfl⟩ := Nat.exists_eq_add_of_le h
      refine ⟨mapDomain (ι c) β + z + Finsupp.single (i₀ c) (n₀ + m''), ?_⟩
      have : v504839 c (w236842 β) + v504839 c d₀ + m • α (i₀ c) = v504839 c d + n₀ • α (i₀ c) := by
        rw [h₀, ← map_nsmul, ← map_nsmul, ← map_add, ← map_add, ← map_add]
        refine congrArg _ (funext fun o => ?_)
        have := hd o
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        zify at this ⊢
        linear_combination this - h1 o
      rw [map_add, map_add, Finsupp.linearCombination_single, ← h2, add_nsmul, add_nsmul, add_nsmul]
      calc _ = β + degree β • α (i₀ c) + v504839 c d₀ + m • α (i₀ c) + m'' • α (i₀ c) := by abel
        _ = v504839 c (w236842 β) + v504839 c d₀ + m • α (i₀ c) + linearCombination ℕ α (mapDomain (ι c) β) + m'' • α (i₀ c) := by
          rw [w463762]; abel
        _ = _ := by rw [this]; abel
    obtain ⟨m, hm⟩ := ((eventually_all_finset s).2 this).exists
    obtain ⟨z₀, e₀⟩ := hm β₀ hβ₀
    refine ⟨v504839 c d₀ + m • α (i₀ c), degree z₀, w646339.1 (by
      rw [w127881, w571072, h₀]; exact mul_ne_zero (w469138 hc _) (pow_ne_zero _ (w469138 hc _))), fun β hβ => ?_⟩
    obtain ⟨z, e⟩ := hm β hβ
    rw [e]
    refine rep z _ (Nat.eq_of_mul_eq_mul_right w314287 ?_)
    rw [← w707902 dg, ← w707902 dg, ← e, ← e₀, map_add, map_add _ β₀, (hs β hβ β₀ hβ₀).1]
  refine ⟨⟨n, α, Finset.univ.filter fun V => ∃ U ∈ 𝒯, ∃ c : w570889 r → w529675 g M, ∀ i, (∀ x : w247873 g r M → ℂ,
    (∀ u ∈ U, x (none, u) ≠ 0) → (∀ o, x (o, c o) ≠ 0) → w097175 x (α i) ≠ 0) → i ∈ V, w419095,
    ⟨fun T hT e => ?_, fun T hT => ?_, fun y _ ⟨V, hV, w328124⟩ hy => ?_⟩, fun T hT T' hT' => ⟨fun ⟨ρ, w873201, hρ⟩ => ?_, ?_⟩,
    fun π i => w899098 _ fun v h => ?_, hom, gen⟩⟩
  · choose c hc using (b.off T hT).2
    exact w469138 hc (fun _ => K + 1) (by rw [← h₀]; exact congrFun e (i₀ c))
  · obtain ⟨⟨U, hU, h⟩, h'⟩ := b.off T hT
    choose c hc using h'
    exact ⟨Finset.univ.filter fun i => w097175 (co M T) (α i) ≠ 0, Finset.mem_filter.2 ⟨Finset.mem_univ _, U, hU, c,
      fun i a => Finset.mem_filter.2 ⟨Finset.mem_univ _, a _ (Finset.prod_ne_zero_iff.1 h) hc⟩⟩,
      Finset.prod_ne_zero_iff.2 fun i h => (Finset.mem_filter.1 h).2⟩
  · obtain ⟨U, hU, c, hc⟩ := (Finset.mem_filter.1 hV).2
    replace hc := fun i h => Finset.prod_ne_zero_iff.1 w328124 i (hc i h)
    have w721243 : ∀ z z', linearCombination ℕ α z = linearCombination ℕ α z' → w097175 y z = w097175 y z' := fun z z' e => by
      have := hy (degree z) (monomial z 1 - monomial z' 1) ((isHomogeneous_monomial _ rfl).sub (isHomogeneous_monomial _
        (Nat.eq_of_mul_eq_mul_right w314287 (by rw [← w707902 dg, ← w707902 dg, e])))) fun T _ => by
          rw [map_sub, w678438, w678438, w388114, w388114, e, sub_self]
      rwa [map_sub, w678438, w678438, one_mul, one_mul, sub_eq_zero] at this
    obtain ⟨w, hw, w784294⟩ := w108307 (Set.range fun o i => (w236842 (α i) o : ℚ)) (fun i => y (w530770 c i))
      (fun i => hc _ fun x _ h => hp c i ▸ w469138 h _) fun p q h => by
        have := w721243 (∑ i, Finsupp.single (w530770 c i) (p i)) (∑ i, Finsupp.single (w530770 c i) (q i)) (by
          simp only [map_sum, Finsupp.linearCombination_single, hp, ← map_nsmul (v504839 c)]
          rw [← map_sum, ← map_sum]
          refine congrArg _ (funext fun o => ?_)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact_mod_cast h (fun i => (w236842 (α i) o : ℚ)) ⟨o, rfl⟩)
        simpa only [w017025, w096916] using this
    rw [← Set.range_comp, Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨τ, rfl⟩ := hw
    have w253539 : y (i₀ c) ≠ 0 := hc _ fun x _ h => h₀ c ▸ w469138 h _
    have w223984 : ∀ k, (∀ x : w247873 g r M → ℂ, (∀ u ∈ U, x (none, u) ≠ 0) → (∀ o, x (o, c o) ≠ 0) → x k ≠ 0) →
        ex (τ k.1) * y (ι c k) ≠ 0 := fun k h => mul_ne_zero (w714227 _) (hc _ fun x a a' => by
      rw [hι, w127881, w096916, pow_one]; exact mul_ne_zero (w469138 a' _) (h x a a'))
    obtain ⟨T, hT, par⟩ := im (fun k => ex (τ k.1) * y (ι c k)) ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 fun u h =>
      w223984 _ fun x a _ => a u h⟩, fun o => ⟨c o, w223984 _ fun x _ a => a o⟩⟩ fun m P hP h => by
        have := hy _ (X (i₀ c) * bind₁ (fun k => C (ex (τ k.1)) * X (ι c k)) P) ((isHomogeneous_X _ _).mul
          (hP.aeval _ fun k => isHomogeneous_C_mul_X _ _)) fun T hT => by
            rw [map_mul, eval_X, w979088]
            refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun n0 => ?_)
            have : ∀ o, co M T (o, c o) ≠ 0 := fun o z => n0 (by
              change w097175 _ _ = 0
              rw [h₀, w099328]
              exact Finset.prod_eq_zero (Finset.mem_univ o) (by rw [z, zero_pow K.succ_ne_zero]))
            obtain ⟨T', hT', s, e⟩ := v563462 (M := M) l w747348 hT fun o => mul_ne_zero (w714227 (τ o))
              (w469138 this (Function.update (fun _ => K + 1) o K))
            rw [← mul_eq_zero_of_right (s ^ m) (h T' hT'), ← w145791 hP, ← e]
            congr 2
            funext k
            rw [map_mul, eval_C, eval_X, mul_assoc]
            exact congrArg _ (by change w097175 _ _ = _; rw [hι, w127881, w096916, pow_one])
        rw [map_mul, eval_X, w979088] at this
        simpa only [map_mul, eval_C, eval_X] using (mul_eq_zero.1 this).resolve_left w253539
    refine ⟨T, hT, w864450 (w225183 dg par) (w203803 ⟨y (i₀ c) ^ N, pow_ne_zero _ w253539, funext fun i => ?_⟩)⟩
    have := w721243 (Finsupp.single i 1 + Finsupp.single (i₀ c) N) (Finsupp.single (w530770 c i) 1 + mapDomain (ι c) (α i)) (by
      simp only [map_add, Finsupp.linearCombination_single, one_smul, hp, ← w463762, dg])
    simp only [w127881, w096916, pow_one, w154265] at this
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, this, w784294]
    refine (w568339 _ _ _).trans ?_
    rw [w400220, w547725]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp, Rat.cast_natCast, mul_comm (τ _)]
  · have cr : ∀ β β', w843587 𝔲 β β' → w097175 (co M T') β * w097175 (co M T) β' = w097175 (co M T') β' * w097175 (co M T) β := fun β β' h => by
      obtain ⟨γ, e, j, j', n0, k⟩ := w917188 (gen T' hT') h
      have s : ∀ j : Fin e → Fin n, ∏ i, v454453 α (co M T') (j i) = ρ ^ e * ∏ i, v454453 α (co M T) (j i) := fun j => by
        simp [hρ, Finset.prod_mul_distrib]
      refine mul_right_cancel₀ n0 ?_
      rw [mul_right_comm, (k _).1, mul_right_comm _ (w097175 (co M T) β), (k _).2, s, s, ← (k _).1, ← (k _).2]
      ring
    choose c hc using (b.off T hT).2
    have e1 : ∀ k, co M T' k = co M T' (k.1, c k.1) / co M T (k.1, c k.1) * co M T k := fun k => by
      rw [div_mul_eq_mul_div, eq_div_iff (hc _)]
      simpa using cr (Finsupp.single k 1) (Finsupp.single (k.1, c k.1) 1) (w837230 (by simp))
    obtain ⟨w, hw, w784294⟩ := w108307 (w354531 𝔲) (fun o => co M T' (o, c o) / co M T (o, c o))
      (fun o => let ⟨u, h⟩ := (b.off T' hT').2 o; left_ne_zero_of_mul ((e1 (o, u)).symm.trans_ne h)) fun p q h => by
        simp only [div_pow, Finset.prod_div_distrib, ← w099328]
        rw [div_eq_div_iff (w469138 hc _) (w469138 hc _)]
        exact cr _ _ (w700094.2 fun v w573381 => by rw [w547725, w547725, w129484, w129484, h v w573381])
    obtain ⟨a, S, m, e2⟩ := w041921 hw
    obtain ⟨m', w694113⟩ := w933235 l w747348 hT (w173464 w419095 m)
    obtain ⟨γ, hγ, e⟩ := b.sep _ m' T' hT' ⟨ex a, w714227 a, funext fun k => by
      rw [e1, Pi.smul_apply, w694113, w784294, e2, w958366, smul_eq_mul, mul_assoc]⟩
    exact ⟨γ, hγ, _, (w251867 l w419095 hT).ge ⟨S, m, rfl⟩, e⟩
  · rintro ⟨γ, hγ, T₁, h, rfl⟩
    refine w864450 ?_ (w225183 dg (((b.mem γ).1 hγ).2 T₁ h.1))
    obtain ⟨S, m, rfl⟩ := (w251867 l w419095 hT).le h
    choose c hc using (b.off T hT).2
    exact ⟨_, w714227 (v945348 (α (i₀ c)) S), funext fun i =>
      (w494767 l w747348 hT (w173464 w419095 m) (α i)).trans (by rw [w304352 (hom i (i₀ c)) m]; rfl)⟩
  · rw [← hα i v h]
    induction α i using Finsupp.induction_linear with
    | zero => simp
    | add a b h h' => rw [Finsupp.mapDomain_add, map_add, map_add, h, h']
    | single k e => simp

end w228282.C
end
end

section
set_option autoImplicit false
noncomputable section
namespace w228282
open Matrix Complex w810138 Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open N
open w056784 (w054713 w541745)

theorem w104403 {w568087 : ℕ} (G : w486896) (l : w326116) (b : w920562) (go : w928204 w568087) (al : w824166 w568087) :
    w018208 w568087 := fun g => w054713.mono (w054713.v873474 (go g) (al g))
    fun M _ ⟨⟨c, 𝒯, hg⟩, ha⟩ r 𝔲 D V hV p hp => by
  have hs := (ha r 𝔲 D).1
  have cl := fun p hp => (hs.sub _ (hs.least p hp).1.1).1.1
  have s1 : ∀ p ∈ w982834 g r, ∀ p' ∈ w982834 g r, w478944 (D.θ p) (D.θ p') → D.v657442 p' ⊆ D.v657442 p := fun p hp p' hp' e =>
    (hs.least p' hp').2 ⟨(hs.least p hp).1.1, w418514 (cl p hp) (hs.least p hp).1.2 hp' e⟩
  obtain ⟨_, nm⟩ := (b.w860498 g r M c 𝒯 hg).fin
  have sp : ∀ γ, w419489 γ → ∀ p ∈ w982834 g r, D.v657442 (v089970 γ.1 p) = v089970 γ.1 '' D.v657442 p := fun γ hγ p hp => by
    rw [v974137.v657442, ← ((w120770 G l hγ (w905032 G l hγ 𝔲 hp)).2.2 p hp).2.2.1]
    refine Set.ext fun _ => ⟨?_, ?_⟩
    · rintro ⟨δ, h1, _, ⟨T, h2, rfl⟩, rfl⟩
      have h3 := (nm _ (w208700 l hγ)).1 δ h1
      refine ⟨_, ⟨_, h3, T, h2, rfl⟩, ?_⟩
      rw [← w963817 G l (w822929 l h3) hγ h2.1, ← w963817 G l hγ (w822929 l h1) h2.1]
      congr 2
      group
    · rintro ⟨_, ⟨δ, h1, T, h2, rfl⟩, rfl⟩
      have h3 := (nm _ hγ).1 δ h1
      refine ⟨_, h3, _, ⟨T, h2, rfl⟩, ?_⟩
      rw [← w963817 G l (w822929 l h1) hγ h2.1, ← w963817 G l hγ (w822929 l h3) h2.1, inv_mul_cancel_right]
  refine ⟨fun p' hp' e => (and_iff_left_of_imp fun e' ⟨W, a1, a2, a3, w560602, w531508⟩ => ⟨W, a1, w418514 a1.1 a2 hp (w203803 e),
    a3, w560602, e' ▸ w531508⟩).2 ((s1 p hp p' hp' e).antisymm (s1 p' hp' p hp (w203803 e))), fun γ hγ =>
      ⟨(w607611 G b hg D hγ hV).1, sp γ hγ p hp, fun ⟨W, a1, a2, a3, w560602, w531508⟩ => ?_⟩⟩
  have hi := w208700 l hγ
  obtain ⟨-, w747348, w583709⟩ := w607611 G b hg D hi a1.1
  refine ⟨_, w747348 a1, ⟨_, a2, w303234 G l hγ hp⟩, Set.image_subset_iff.2 fun T hT => (a3 hT).elim fun T' h => ?_,
    w560602.trans w583709.ge, Set.forall_mem_image.2 fun T hT => ?_⟩
  · rw [Set.mem_preimage, ← h.2, w303234 G l hγ (w368519 hV h.1)]
    exact h.1
  · have h := w368519 a1.1 hT
    have := w531508 T hT
    rw [sp γ hγ p hp] at this
    rw [sp _ hi T h]
    exact ((w607611 G b hg D hi (cl T h)).2.2.trans_le this).trans_eq
      (congrArg₂ _ (w607611 G b hg D hγ (cl p hp)).2.2 w583709.symm)

end w228282
end
end

section
set_option autoImplicit false
noncomputable section
namespace w228282
open Matrix Complex w810138 Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open N
open w056784 (w054713 w541745)

theorem w145246 {w568087 : ℕ} (G : w486896) (l : w326116) (k : w582045) (b : w920562) (a : w350316) (go : w928204 w568087)
    (al : w824166 w568087) (am : w039645 w568087) : w714570 w568087 := fun g =>
    w054713.mono (w054713.v873474 (w054713.v873474 (go g) (al g)) (am g))
    fun M _ ⟨⟨⟨c, 𝒯, hg⟩, ha⟩, as⟩ r 𝔲 D V Z T₁ hV hT₁ hO w512847 hn hr => by
  obtain ⟨c₀, hc⟩ := ((b.w860498 g r M c 𝒯 hg).off _ hO.1).2 none
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 (D.v164908 hO.1)
  have c1 := w356429 b hT₁ M
  obtain ⟨T, hT, e0, h1, h2, h3, h4⟩ := w877251 l hT₁ (P := fun p => (co M p (none, c₀) ≠ 0 ∧ v454453 D.α (co M p) i₀ ≠ 0) ∧
    (∀ i, v454453 Z.β (co M p) i ≠ 0 ∧ v454453 Z.β' (co M p) i ≠ 0) ∧ p ∈ V ∩ Z.Z) (((w584159 c1 hc).and (w584159 (w811017 c1 D.α) hi)).and
      ((eventually_all.2 fun i => (w584159 (w811017 c1 Z.β) (hO.2 i).1).and (w584159 (w811017 c1 Z.β') (hO.2 i).2)).and
        (eventually_of_mem (ball_mem_nhds _ one_pos) w512847))) hn
  obtain ⟨𝔩, a1, a2, a3⟩ := as r T (none, c₀) hT h2 fun t h => (h1 t h).1.1
  rw [e0] at hr ⊢
  have c2 := w356429 b hT M
  have w915672 : w750543 fun t => D.θ (T t) := w811017 c2 D.α
  obtain ⟨W, w247127, w187560, w850106, w392929⟩ := w877237 G (θ := D.θ) D.model w915672 fun t h => ⟨hT.2 t h, (h1 t h).1.2⟩
  have w905775 : w750543 fun t => F.v343061 D.θ i₀ (T t) := fun i => (w915672 i).fun_div (w915672 i₀) fun t h => (h1 t h).1.2
  have w383179 : w750543 fun t => F.v343061 (co M) (none, c₀) (T t) := fun i => (c2 i).fun_div (c2 _) fun t h => (h1 t h).1.1
  have w705478 := (G.f.w611068 _ _ _ _ _ w905775 w383179 w392929).2 fun j => w212789 k w905775 (f := fun t => F.v343061 (co M) (none, c₀) (T t) j)
    (fun _ => w383179 j) fun t ht => w309104 (x := D.θ (T t)) (h1 t ht).1.2
      (((b.w404797 g r M c 𝒯 hg 𝔲 D).2 Z _ ⟨hT.2 t ht, (h1 t ht).2.1⟩).2.2.1 (h1 t ht).2.2.2 _ j)
  have w531508 := a3 (0 + w457948 𝔩 (T 0)) _ (w988986 G (w := fun _ => Empty.elim) (·.elim) hT.1 (fun j => (j 0).elim)
    fun Δ h => w436666 l h a1 a2) w705478
  have w560602 := a3 _ _ (h3 _ (hr 𝔩 a1 (h4 _ _ a1 a2))) w705478
  obtain ⟨𝔥, n1, w570428, w074350, w809400⟩ := w889782 l D.symm a1
  have w888237 := (ha r 𝔲 D).2 _ _ n1 w570428
  have w539055 := v974137.w090634 l (ha r 𝔲 D) a1.1
  have w892391 : D.w060384 _ := ⟨_, _, n1, w570428, rfl⟩
  refine ⟨W, w247127, w187560, w850106 V hV fun t h => (h1 t h).2.2.1, by omega, fun τ hτ => (D.w522308 G (((ha r 𝔲 D).1.least τ
    (w368519 w247127.1 hτ)).2 ⟨w892391, w850106 _ ((ha r 𝔲 D).1.sub _ w892391).1.1 (fun t h => w884074 _ (w208748 w074350 _ (a2 t h))) hτ⟩)).trans ?_⟩
  simp only [v974137.w293545, v974137.w357546] at w888237 w539055 ⊢
  omega

end w228282
end
end

section
set_option autoImplicit false
noncomputable section
namespace w228282
open Matrix Complex w810138 Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open N
open w056784 (w054713 w541745)

theorem w537544 {w568087 : ℕ} (G : w486896) (l : w326116) (b : w920562) (go : w928204 w568087) (ju : w714570 w568087)
    (w636601 : w018208 w568087) : w302155 w568087 := fun g =>
    w054713.mono (w054713.v873474 (w054713.v873474 (go g) (ju g)) (w636601 g))
    fun M _ ⟨⟨⟨c, 𝒯, hg⟩, ju⟩, w636601⟩ r 𝔲 D V T₁ hV hT₁ h1 h2 ⟨t₀, t1, t2⟩ => by
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  have hp := hT₁.2 0 z0
  obtain ⟨⟨_, -, s1⟩, s2⟩ := b.w404797 g r M c 𝒯 hg 𝔲 D
  obtain ⟨Z, -, w512847⟩ := s1 _ hp
  obtain ⟨w624511, -, -, S, w886459, w407511⟩ := s2 Z _ w512847
  obtain ⟨T, hT, e0, r1, -, r2, w080042⟩ := w877251 l hT₁ (P := fun p => p ∈ V ∧ (AnalyticAt ℂ S fun i j => p i j) ∧
    Matrix.of (S p) ∈ w821985 ℂ 𝔲 ∧ p + v394629 g (Matrix.of (S p)) ∈ Z.Z) ((eventually_of_mem (ball_mem_nhds _ one_pos) h1).and
      (w076997 hT₁ w886459 w407511)) ⟨t₀, t1, fun e => t2 (by rw [e]; exact w529582 _ hp)⟩
  rw [e0] at hp w624511 t2 ⊢
  have m := fun T h => ((l.w556812 g r).2.2 T h).2.2.2.2.2 𝔲 D.symm
  obtain ⟨U, w094317⟩ : ∃ U : ℂ → w300491 (g + r), ∀ t, U t = T t + v394629 g (Matrix.of (S (T t))) := ⟨_, fun _ => rfl⟩
  have a1 : ∀ t ∈ ball (0 : ℂ) 1, U t ∈ v460018 (v482476 g 𝔲) (T t) := fun t h => (m _ (hT.2 t h)).2.2.2.ge ⟨_, (r1 t h).2.2.1, w094317 t⟩
  have a3 := w956559 hT (fun t h => (r1 t h).2.1) w094317
  have w560602 := a1 0 z0
  have w := fun T T' h h' => ((l.w077218 g r _ T (m T h).2.1).2.1 T' h').2.1
  have hV' := ((((b.w946606 g r M c 𝒯 hg 𝔲 D).2.1 ⊤).2.1 V).1 hV).2
  refine ((w636601 r 𝔲 D V hV _ hp).1 _ w560602.1 ((D.sep _ hp _ w560602.1).2 (w884074 _ w560602))).2 (ju r 𝔲 D V Z U hV
    ⟨a3, fun t h => (a1 t h).1⟩ (w624511 w560602) (fun t h => ⟨hV' _ (r1 t h).1 (a1 t h), by rw [w094317]; exact (r1 t h).2.2.2⟩) ?_
      fun 𝔩 w747348 w583709 => w988986 G hT.1 a3 (r2 _ h2) (U := w481299 (𝔩 ⊓ w240665 𝔲 (U 0)) (U 0)) fun Δ h => ?_)
  · by_contra! h
    refine t2 (w080042 _ _ (m _ hp).2.1 (fun t ht => ?_) t₀ t1)
    rw [← w _ _ hp w560602, ← h t ht, w _ _ (hT.2 t ht) (a1 t ht)]
    exact w529582 _ (hT.2 t ht)
  rw [((l.w077218 g r _ _ w747348).2.2.2.1 _ ((m _ w560602.1).1.w831843 l)).2.2.1]
  exact ⟨w436666 l h w747348 w583709, w666415 le_sup_right _ (w164644 l D.symm w560602.1 (w961993 h fun t ht =>
    ⟨_, (r1 t ht).2.2.1, by rw [w094317, add_sub_cancel_left]; rfl⟩))⟩

end w228282
end
end

section
set_option autoImplicit false
noncomputable section
namespace w228282.w642562.K
open Matrix w810138
variable {g r M : ℕ}
open w056784 (w054713 w541745)

theorem w933091 (w568087 : ℕ) : w283121 w568087 := by
  refine fun g M _ r 𝔲 D => ⟨fun T hT k e _ hk h0 h1 => ?_, fun i i' _ => w700094.1 (D.hom i i')⟩
  classical
  let p : w247873 g r M →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (e j).toNat
  let n : w247873 g r M →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (-e j).toNat
  have d : ∀ j, (p j : ℤ) - n j = e j := fun j => Int.toNat_sub_toNat_neg _
  have l : w843587 𝔲 p n := w700094.2 ⟨by
    simp only [← d, Finset.sum_sub_distrib, sub_eq_zero] at h0
    exact_mod_cast h0, fun S hS => by simpa only [← d, Int.cast_sub, Int.cast_natCast] using h1 S hS⟩
  obtain ⟨γ, m, h2, h3⟩ := D.gen T hT {p, n} (by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl | rfl) _ (rfl | rfl)
    exacts [⟨rfl, fun _ _ => rfl⟩, l, ⟨l.1.symm, fun S hS => (l.2 S hS).symm⟩, ⟨rfl, fun _ _ => rfl⟩])
  obtain ⟨a, ha⟩ := h3 p (by simp)
  obtain ⟨b, hb⟩ := h3 n (by simp)
  have w097175 : ∀ (β : w247873 g r M →₀ ℕ) (a : Fin m → Fin D.n), β + γ = ∑ l, D.α (a l) →
      (∏ j, w228282.co M T j ^ β j) * ∏ j, w228282.co M T j ^ γ j = ∏ l, D.θ T (a l) := fun β a h => by
    simp only [v974137.θ, v454453, fun β : w247873 g r M →₀ ℕ => Finsupp.prod_fintype β (fun k e => w228282.co M T k ^ e) fun _ => pow_zero _]
    rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← pow_add, Finset.prod_pow_eq_pow_sum, ← Finsupp.add_apply, h, Finsupp.coe_finsetSum, Finset.sum_apply]
  have w586492 : ∏ j, w228282.co M T j ^ γ j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => by
    by_cases h : j ∈ γ.support
    · exact pow_ne_zero _ (h2 j h)
    · rw [Finsupp.notMem_support_iff.1 h, pow_zero]; exact one_ne_zero
  have z : ∀ (x : ℂ) (e : ℤ), x ^ e = x ^ e.toNat / x ^ (-e).toNat := fun x e => by
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg e <;> simp
  rw [Finset.prod_congr rfl fun j _ => z _ (e j), Finset.prod_div_distrib, ← mul_div_mul_right _ _ w586492]
  refine (congrArg₂ (· / ·) (w097175 p a ha) (w097175 n b hb)).symm ▸ ?_
  beta_reduce
  rw [← Finset.prod_div_distrib]
  exact prod_mem fun l _ => hk (a l, b l)

end w228282.w642562.K
end
end

