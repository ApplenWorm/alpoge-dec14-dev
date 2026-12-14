import P.M84396
import P.M99357
import P.M95820

set_option autoImplicit false
noncomputable section
namespace w175273.w915989
open w581521 w892357 Matrix
open w810138 (w478944 w300491)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : w892357 g} {V W : Set (B.P r)} {l l' : B.L r} {p q : B.P r}

theorem w873907 (a : w481439) {γ γ' : w810138.w467740 (g + r)} (h : w228282.w419489 γ) (h' : w228282.w419489 γ') (δ δ' : w473129 B.D.n) (hp : p ∈ B.X r) :
    v481252 γ' δ' (v481252 γ δ p) = v481252 (γ' * γ) (δ' * δ) p := Prod.ext (w228282.w963817 a.G a.l h h' hp.1).symm (v286093.w963817 _ _ _).symm
theorem w884074 (h : p ∈ W) : p ∈ w892357.w059429 M W :=
  ⟨1, one_mem _, 1, one_mem _, p, h, Prod.ext (w228282.v834731 _).symm (v286093.v834731 _).symm⟩
theorem w573963 (a : w481439) (h : W ⊆ B.X r) (s : V ⊆ w892357.w059429 M W) : w892357.w059429 M V ⊆ w892357.w059429 M W := by
  rintro _ ⟨γ, u, δ, v, z, c, rfl⟩
  obtain ⟨γ', u', δ', v', z, d, rfl⟩ := s c
  exact ⟨γ * γ', mul_mem u u', δ * δ', mul_mem v v', z, d, w873907 a (w228282.w822929 a.l u') (w228282.w822929 a.l u) _ _ (h d)⟩
theorem w471515 (a : w481439) (h : W ⊆ B.X r) {γ δ} (u : γ ∈ w228282.w457624 g r M) (v : δ ∈ B.D.w499190 M) :
    w892357.w059429 M (v481252 γ δ '' W) = w892357.w059429 M W := by
  refine (w573963 a h ?_).antisymm ?_
  · rintro _ ⟨z, c, rfl⟩
    exact ⟨γ, u, δ, v, z, c, rfl⟩
  · rintro _ ⟨γ', u', δ', v', z, c, rfl⟩
    have w := mul_mem u' (inv_mem u)
    refine ⟨_, w, _, mul_mem v' (inv_mem v), _, ⟨z, c, rfl⟩,
      .symm ((w873907 a (w228282.w822929 a.l u) (w228282.w822929 a.l w) _ _ (h c)).trans ?_)⟩
    rw [inv_mul_cancel_right, inv_mul_cancel_right]; rfl
theorem w208748 (h : l ≤ l') (p : B.P r) : v460018 l p ⊆ v460018 l' p := fun _ u => ⟨w228282.w208748 h.1 _ u.1, u.2.1, v286093.w627527 h.2 u.2.2⟩
theorem w695619 (a : w481439) (t : w432984) (l1 : w436873) (w894543 : 3 ∣ M) (h : w668408 l q) (u : p ∈ w892357.w059429 M (v460018 l q)) :
    ∃ l', (w668408 l' p ∧ v460018 l' p ⊆ w892357.w059429 M (v460018 l q)) ∧ ∀ 𝔲, w228282.v482476 g 𝔲 ≤ l.1 → w228282.v482476 g 𝔲 ≤ l'.1 := by
  obtain ⟨γ, g1, δ, g2, z, hz, rfl⟩ := u
  obtain ⟨η, -, -, -, t2⟩ := (t g r B).1 γ (w228282.w822929 a.l g1) δ (w234091.w912113 w894543 g2)
  obtain ⟨l', w391106, -, -, w823203⟩ := t2 l
  obtain ⟨n, k⟩ := ((l1 g r B).2 l q).1 h
  obtain ⟨n', e, -⟩ := (((l1 g r B).2 l q).2 n).2.2.1 z hz
  obtain ⟨-, w748634, w874698, -⟩ := w823203 z n'
  refine ⟨l', ⟨w748634 ((k z).1 hz), w874698.ge.trans ?_⟩, (w228282.w120770 a.G a.l (w228282.w822929 a.l g1) w391106).2.1⟩
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨γ, g1, δ, g2, w, e.le hw, rfl⟩

theorem w583026 (a : w481439) (x : w037870) : w988841 := by
  intro w391106 t w293067 l1 _ _ fx _ _ al w986635 cm S mk g
  refine w228282.w143928.mono (w228282.w143928.v873474 (a.b.w043067 g) (w228282.w143928.v873474 (al g) (mk g))) ?_
  rintro M M0 ⟨⟨c, 𝒯, hg⟩, al, mk⟩ r 𝔲 𝒟 w894543 B
  obtain ⟨w925231, az⟩ := (S.C B.D).base M M0 w894543
  replace al := al r 𝔲 𝒟 w894543 B _ _ _ w925231
  obtain ⟨ζ₁, w617143, mk⟩ := mk r 𝔲 𝒟 w894543 B
  obtain ⟨w183258, z0, w085608⟩ := v418731 (w228282.w556295.1 (w228282.w005768 M0)) az
  obtain ⟨ζ, z, f⟩ := v418731 z0 w617143
  have b := a.b.w860498 g r M c 𝒯 hg
  obtain ⟨L1, L2⟩ := l1 g r B
  replace L1 := L1 𝔲 𝒟.symm
  have no : ∀ {l : B.L r} {p}, w668408 l p → w496948 l p := fun h => ((L2 _ _).1 h).1
  have w943191 : ∀ {l : B.L r} {p}, w668408 l p → v460018 l p ⊆ B.X r := fun h => ((L2 _ _).2 (no h)).2.1
  have w531197 : ∀ {l : B.L r} {p}, w668408 l p → w892357.w059429 M (v460018 l p) ⊆ B.X r := fun h _ u =>
    let ⟨_, k, _⟩ := w695619 a t l1 w894543 h u
    w943191 k.1 ((L2 _ _).2 (no k.1)).1
  refine ⟨ζ, z, ?_, ?_, fun p hp => ⟨⟨⟨_, p, (L1 p hp).1, le_sup_right, rfl⟩, w884074 ((L2 _ _).2 (no (L1 p hp).1)).1⟩, ?_⟩,
    fun σ s p hp => ?_, fun N => ?_⟩
  · obtain ⟨𝔭, hp, h⟩ := (a.l.w556812 g r).2.1
    obtain ⟨τ, hτ⟩ := (a.G.f.w079153 g).2.2.2
    have m : (_, B.D.y₀) ∈ B.X r := ⟨((a.l.w176739 g r).2.1 τ hτ 0 0 isSymm_zero).1, mem_connectedComponentIn B.D.mem⟩
    have A : ∀ p ∈ B.X r, w668408 (𝔭, ⊤) p := fun p u => ⟨(h p.1 u.1).1, w105584 u, fun _ _ _ _ => trivial, L.w889875⟩
    exact ⟨_, _, A _ m, fun Y u => (hp Y).2 ((L1 _ m).2.1.1.2.1 Y u),
      Set.Subset.antisymm (fun p u => w884074 ((((L2 _ _).1 (A _ m)).2 p).2 (A p u))) (w531197 (A _ m))⟩
  · rintro _ ⟨l, q, h, u, rfl⟩
    obtain ⟨N, hN⟩ := w995024 𝒟
    have cc : ∀ k, ContinuousOn (fun T => w228282.co M T k) (w228282.w982834 g r) := fun k T v =>
      (((a.b.hB1 g r).1 T v).2.2.1 _).continuousAt.continuousWithinAt
    refine ⟨(al l q (no h) u).1, w754098 a.G.f.w177008 (fun i => ContinuousOn.mul (continuousOn_finset_prod _ fun k _ =>
      ((cc k).comp continuousOn_fst fun p v => (w531197 h v).1).pow _)
      (((x.w257646 B.D).2.1 _ (w925231.w499379 i.2).1).1.comp continuousOn_snd fun p v => (w531197 h v).2))
      (fun p v => w039350 (𝒟.v164908 (w531197 h v).1) (w925231.model.ne _ (w531197 h v).2)) fun p v => ?_⟩
    obtain ⟨l', k, -⟩ := w695619 a t l1 w894543 h v
    refine closure_mono (fun w m => ?_) (w986635 g r B M c 𝒯 hg l' p k.1)
    refine ⟨k.2 m.1, fun i j => ?_⟩
    obtain ⟨o, ho⟩ := (b.off w.1 m.1.1.1).2 none
    exact (w143258 (x := 𝒟.θ w.1) (x' := (S.C B.D).θ M w.2) j i).symm ▸
      mul_mem (w141389 hN (Function.ne_iff.2 ⟨_, ho⟩) m.2.1 _ _) (cm _ _ M _ M0 w894543 m.2.2 _ _)
  · rintro _ ⟨⟨l, q, h, u, rfl⟩, m⟩
    obtain ⟨l', k, k'⟩ := w695619 a t l1 w894543 h m
    exact w573963 a (w943191 h) ((w208748 (l := w240665 𝔲 p) ⟨sup_le (k.1.1.w731507 a.l) (k' 𝔲 u), sInf_le k.1.2.2⟩ p).trans k.2)
  · obtain ⟨s1, s2⟩ := w085608 σ (f σ s).1
    obtain ⟨T, u, m, c1⟩ := a.b.w094850 g r M M0 hg.w670872 σ s1 p.1 hp.1
    obtain ⟨e1, e2⟩ := (S.C B.D).ex M σ M0 w894543 s2
    obtain ⟨q, v, m', c2⟩ := e1 p.2 hp.2
    have c0 := w469259 𝒟 (p := p) (p' := (T, q)) c1 (e2 _ _ _ m' c2)
    obtain ⟨w, n⟩ := (mk σ (f σ s).2 p hp).2 _ c0
    have w456038 := (L1 p hp).2.2.2
    have w475049 := (L1 _ c0.2.1).2.2.2
    rw [(a.b.w878281 g r σ _ _ u 𝔲 m 𝒟.symm).1, (a.G.conj g σ _ _ _ m.pure).1, (w391106 S B.E σ _ _ w n).1, ← w456038] at w475049
    exact ⟨_, c0, Nat.add_right_cancel ((al _ _ (no (L1 _ c0.2.1).1) le_sup_right).2.trans ((Nat.add_right_cancel w475049).trans
      (al _ p (no (L1 p hp).1) le_sup_right).2.symm))⟩
  · obtain ⟨c', F, c0, w461042, w293067⟩ := w293067 g r B
    choose 𝒩 w036739 w610743 using fun p : w473129 B.E.n × B.D.w498032 => (fx g r B).2 p.1 p.2 c' N c0
    obtain ⟨s, hs⟩ := b.fin
    have w379032 := ((x.idx B.D).1 M M0).2
    refine ((s.finite_toSet.prod ((Set.finite_range fun k : _ ⧸ (B.D.w499190 M).subgroupOf (B.D.w499190 1) => k.out.1).prod
      (w461042.biUnion fun p _ => w036739 p))).image fun k => w892357.w059429 M (v481252 k.1⁻¹ k.2.1⁻¹ '' {z | w668408 k.2.2 z})).subset ?_
    rintro _ ⟨-, l, q, h, sz, rfl⟩
    obtain ⟨γ, g1, δ, g2, k, w456038, w475049⟩ := w293067 q (w943191 h ((L2 _ _).2 (no h)).1)
    obtain ⟨η, -, -, -, t2⟩ := (t g r B).1 γ g1 δ g2
    obtain ⟨l', -, -, w823203, w748634⟩ := t2 l
    obtain ⟨-, w874698, w673434, -⟩ := w748634 q (no h)
    obtain ⟨γ', w731638, w969539, w120277⟩ := (hs γ g1).2
    have w393090 := QuotientGroup.eq.1 (QuotientGroup.out_eq' (s := (B.D.w499190 M).subgroupOf (B.D.w499190 1))
      (QuotientGroup.mk ⟨δ, w234091.w912113 (one_dvd 3) g2⟩))
    refine ⟨(γ', _, l'), ⟨w731638, ⟨QuotientGroup.mk ⟨δ, w234091.w912113 (one_dvd 3) g2⟩, rfl⟩, Set.mem_biUnion w456038 ((w610743 k l' _ w475049 (w823203 N sz)).1 (w874698 h))⟩,
      .trans (congrArg _ ?_) (w471515 a (w943191 h) w120277 w393090)⟩
    rw [show {z | w668408 l' z} = v481252 γ δ '' v460018 l q from w673434 ▸ Set.ext fun z => (((L2 _ _).1 (w874698 h)).2 z).symm, Set.image_image]
    exact Set.image_congr fun z u => w873907 a g1 (w228282.w208700 a.l w969539) _ _ (w943191 h u)
end w175273.w915989
