import Mathlib
import R.M25534
import R.M86799
import R.M86160
import R.M67315
import R.M88175
import R.M73645
import R.M95398
import R.M97060
import R.M04562
import R.M32175
import R.M33473
import R.M26590
import R.M90830
import R.M29553
import R.M99909
import R.M80962
import R.M88869
import R.M27649

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

section Compare

variable {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
  {p : X ⟶ Spec (CommRingCat.of k)} [LocallyOfFiniteType p] [AlgebraicGeometry.Smooth p]

private theorem w447435 (X : Scheme.{u}) {A B : (X.Opens)ᵒᵖ} (g₁ g₂ : A ⟶ B) :
    X.presheaf.map g₁ = X.presheaf.map g₂ :=
  congrArg X.presheaf.map (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

private theorem w946621 {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U)
    (w : Γ(U.toScheme, ⊤)) :
    V.topIso.hom.hom ((X.homOfLE h).appTop.hom w)
      = (X.presheaf.map (homOfLE h).op).hom (U.topIso.hom.hom w) := by
  have key : (X.homOfLE h).appTop ≫ V.topIso.hom
      = U.topIso.hom ≫ X.presheaf.map (homOfLE h).op := by
    simp
    exact Eq.trans (X.presheaf.map_comp _ _).symm
      (Eq.trans (w447435 X _ _) (X.presheaf.map_comp _ _))
  have h2 := congrArg (fun f : Γ(U.toScheme, ⊤) ⟶ Γ(X, V) => CommRingCat.Hom.hom f w) key
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
  exact h2

private theorem w971593 (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (D : X.IdealSheafData)
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U)
    {y : Γ(X, U)} (hy : y ∈ D.ideal ⟨U, hU⟩) :
    (X.presheaf.map (homOfLE h).op).hom y ∈ D.ideal ⟨V, hV⟩ := by
  have hcomap : D.ideal ⟨U, hU⟩
      ≤ (D.ideal ⟨V, hV⟩).comap (X.presheaf.map (homOfLE h).op).hom :=
    D.ideal_le_comap_ideal h
  exact hcomap hy

private theorem w423478 (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (D E : X.IdealSheafData)
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U)
    (hDE : D.ideal ⟨U, hU⟩ ≤ E.ideal ⟨U, hU⟩) : D.ideal ⟨V, hV⟩ ≤ E.ideal ⟨V, hV⟩ := by
  let _ : Algebra k Γ(X, U) := w574930 k p U
  have : IsNoetherianRing Γ(X, U) :=
    w411460 k p ⟨U, hU⟩ (w689981 k p U)
  obtain ⟨s, hs⟩ : (D.ideal ⟨U, hU⟩).FG := IsNoetherian.noetherian _
  have hs' : Ideal.span (↑s : Set Γ(X, U)) = D.ideal ⟨U, hU⟩ := hs
  have w477261 : D.ideal ⟨V, hV⟩
      = Ideal.span ((X.presheaf.map (homOfLE h).op).hom '' (↑s : Set Γ(X, U))) :=
    w483822 D hU hV h (↑s : Set Γ(X, U)) hs'.symm
  rw [w477261, Ideal.span_le]
  rintro _ ⟨y, hy, rfl⟩
  have w492350 : y ∈ D.ideal ⟨U, hU⟩ := by
    rw [← hs']
    exact Ideal.subset_span hy
  exact w971593 k p E hU hV h (hDE w492350)

private theorem w613143 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {V : X.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c c' : w624375 p V n) (j : Fin n) (w721131 : c'.v724479 j = c.v724479 j)
    (D : X.IdealSheafData) (hD : w360251 D V = c.w230504 {j}) :
    w360251 D V = c'.w230504 {j} := by
  have h1 : D.ideal ⟨V, hV⟩
      = Ideal.span (c.v724479 '' ((({j} : Finset (Fin n))) : Set (Fin n))) :=
    c.w301477 hV D {j} hD
  refine w171447 hV c' D {j} ?_
  rw [h1, Finset.coe_singleton, Set.image_singleton, Set.image_singleton, w721131]

theorem w245321 (A : X.IdealSheafData) {μ : ℕ}
    (hμ : 1 ≤ μ) (N : List X.IdealSheafData) (H₁ H₂ : X.IdealSheafData)
    (w710292 : w059955 p (H₁ :: N)) (w512207 : w059955 p (H₂ :: N))
    (hadm₁ : w636910 k p A μ H₁)
    (hadm₂ : w636910 k p A μ H₂)
    (x : X) (hx : x ∈ w185976 A μ) :
    ∃ (V : X.Opens) (_ : IsAffineOpen V) (hxV : x ∈ V) (n : ℕ) (c₁ : w624375 p V n)
      (c₂ : w624375 p V n) (γ : ℕ → Option (Fin n)) (j₀ : Fin n),
      w360251 H₁ V = c₁.w230504 {j₀} ∧
      w360251 H₂ V = c₂.w230504 {j₀} ∧
      w692866 k p A μ c₁ j₀ ∧
      w692866 k p A μ c₂ j₀ ∧
      (X.presheaf.germ V x hxV).hom (c₁.v724479 j₀) ∈
        IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) ∧
      (X.presheaf.germ V x hxV).hom (c₂.v724479 j₀) ∈
        IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) ∧
      (∀ j : Fin n, j ≠ j₀ → c₂.v724479 j = c₁.v724479 j) ∧
      (∀ i : ℕ, ∀ hi : i < N.length,
        (γ i = none → w360251 (N[i]'hi) V = ⊤) ∧
          ∀ j : Fin n, γ i = some j → w360251 (N[i]'hi) V = c₁.w230504 {j}) ∧
      (∀ i i' : ℕ, i < N.length → i' < N.length → ∀ j : Fin n,
        γ i = some j → γ i' = some j → i = i') ∧
      (∀ i : ℕ, γ i ≠ some j₀) := by
  classical
  have w193145 : x ∈ H₁.support := hadm₁.w151882 hμ hx
  have w551425 : x ∈ H₂.support := hadm₂.w151882 hμ hx
  obtain ⟨U₁, hU₁, w240482, w325282⟩ := (w712406 k p A μ H₁).mp hadm₁ x
  obtain ⟨n₁, d₁, i₁, w654463, w149838⟩ :
      ∃ (n : ℕ) (c : w624375 p U₁ n) (j : Fin n),
        w360251 H₁ U₁ = c.w230504 {j} ∧ w692866 k p A μ c j := by
    rcases w325282 with ⟨hdisj, -⟩ | hc
    · exact absurd w240482 (Set.disjoint_left.mp hdisj hx)
    · exact hc
  obtain ⟨U₂, hU₂, w301205, w955360⟩ := (w712406 k p A μ H₂).mp hadm₂ x
  obtain ⟨n₂, d₂, i₂, w986598, w805925⟩ :
      ∃ (n : ℕ) (c : w624375 p U₂ n) (j : Fin n),
        w360251 H₂ U₂ = c.w230504 {j} ∧ w692866 k p A μ c j := by
    rcases w955360 with ⟨hdisj, -⟩ | hc
    · exact absurd w301205 (Set.disjoint_left.mp hdisj hx)
    · exact hc
  have hM₁ : H₁.ideal ⟨U₁, hU₁⟩ ≤ (w054139 k p A μ).ideal ⟨U₁, hU₁⟩ := by
    have h1 : H₁.ideal ⟨U₁, hU₁⟩
        = Ideal.span (d₁.v724479 '' ((({i₁} : Finset (Fin n₁))) : Set (Fin n₁))) :=
      d₁.w301477 hU₁ H₁ {i₁} w654463
    rw [h1, Finset.coe_singleton, Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff]
    exact (w945913 k p A μ hU₁ d₁ i₁).mp w149838
  have hM₂ : H₂.ideal ⟨U₂, hU₂⟩ ≤ (w054139 k p A μ).ideal ⟨U₂, hU₂⟩ := by
    have h1 : H₂.ideal ⟨U₂, hU₂⟩
        = Ideal.span (d₂.v724479 '' ((({i₂} : Finset (Fin n₂))) : Set (Fin n₂))) :=
      d₂.w301477 hU₂ H₂ {i₂} w986598
    rw [h1, Finset.coe_singleton, Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff]
    exact (w945913 k p A μ hU₂ d₂ i₂).mp w805925
  have w394927 := (w992416 p (H₁ :: N)).mp w710292
  have w004066 := (w992416 p (H₂ :: N)).mp w512207
  have w687461 : w700544 H₂ :=
    ((w887372 p H₂).mp (w004066.1 H₂ (by simp))).1
  obtain ⟨⟨W₂, hW₂⟩, f₂, w109278, -, w305162⟩ := w687461 x
  obtain ⟨W, hxW, m₀, c₀, a, hainj, w221168, w189300⟩ := (w394927.2 x).w196662
  obtain ⟨V₀, w887409, w233381, w584453⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hxW
  have w846249 : IsAffineOpen V₀ := w887409
  have w596460 : ∀ i : ℕ, ∀ hi : i < (H₁ :: N).length,
      (a i = none → w360251 ((H₁ :: N)[i]'hi) V₀ = ⊤) ∧
        ∀ j : Fin m₀, a i = some j →
          w360251 ((H₁ :: N)[i]'hi) V₀ = (c₀.v243971 w584453).w230504 {j} := by
    intro i hi
    refine ⟨fun hn => w723250 _ w584453 (w221168 i hi hn), ?_⟩
    intro j hj
    exact w575961 w584453 c₀ _ {j} (w189300 i hi j hj)
  have w076145 : ∀ i i' : ℕ, i < (H₁ :: N).length → i' < (H₁ :: N).length →
      ∀ j : Fin m₀, a i = some j → a i' = some j → i = i' := by
    intro i i' hi hi' j h1 h2
    exact hainj i hi i' hi' j h1 h2
  obtain ⟨U', hU', w181987, n', c', a', w329843, w376249, w973036⟩ :=
    w870942 (H₁ :: N) x V₀ w846249 w233381 (c₀.v243971 w584453) a w596460 w076145
  have w262220 : 0 < (H₁ :: N).length := by simp
  obtain ⟨j₀, w095346⟩ : ∃ t : Fin n', a' 0 = some t := by
    cases h0 : a' 0 with
    | none =>
      exfalso
      have htop := (w329843 0 w262220).1 h0
      simp only [List.getElem_cons_zero] at htop
      exact w042609 H₁ U' htop x w181987 w193145
    | some t => exact ⟨t, rfl⟩
  have w946876 : w360251 H₁ U' = c'.w230504 {j₀} := by
    have h1 := (w329843 0 w262220).2 j₀ w095346
    simpa only [List.getElem_cons_zero] using h1
  obtain ⟨γ, w898550, w719604⟩ :
      ∃ γ : ℕ → Option (Fin n'),
        (∀ i : ℕ, i < N.length → γ i = a' (i + 1)) ∧
        (∀ i : ℕ, ¬ i < N.length → γ i = none) :=
    ⟨fun i => if i < N.length then a' (i + 1) else none, fun i hi => if_pos hi,
      fun i hi => if_neg hi⟩
  have w570326 : w032451 γ N.length := by
    intro i i' hi hi' j hj hj'
    rw [w898550 i hi] at hj
    rw [w898550 i' hi'] at hj'
    have h1 : i + 1 < (H₁ :: N).length := by
      simp only [List.length_cons]
      omega
    have h2 : i' + 1 < (H₁ :: N).length := by
      simp only [List.length_cons]
      omega
    have h3 := w376249 (i + 1) (i' + 1) h1 h2 j hj hj'
    omega
  have w483976 : ∀ i : ℕ, γ i ≠ some j₀ := by
    intro i hcon
    by_cases hi : i < N.length
    · rw [w898550 i hi] at hcon
      have h1 : i + 1 < (H₁ :: N).length := by
        simp only [List.length_cons]
        omega
      have h3 := w376249 (i + 1) 0 h1 w262220 j₀ hcon w095346
      omega
    · rw [w719604 i hi] at hcon
      exact Option.some_ne_none j₀ hcon.symm
  have w118422 : w732501 c' γ N := by
    intro i hi
    have w640915 : i + 1 < (H₁ :: N).length := by
      simp only [List.length_cons]
      omega
    have w515234 : (H₁ :: N)[i + 1]'w640915 = N[i]'hi := by simp
    refine ⟨?_, ?_⟩
    · intro hnone
      have ha' : a' (i + 1) = none := by
        rw [← w898550 i hi]
        exact hnone
      have htop := (w329843 (i + 1) w640915).1 ha'
      rw [w515234] at htop
      exact htop
    · intro j hj
      have ha' : a' (i + 1) = some j := by
        rw [← w898550 i hi]
        exact hj
      have h2 := (w329843 (i + 1) w640915).2 j ha'
      rw [w515234] at h2
      exact h2
  have w254376 : ∀ i : ℕ, ∀ hi : i < N.length, ∀ j : Fin n',
      γ i = some j → x ∈ (N[i]'hi).support := by
    intro i hi j hj
    have w640915 : i + 1 < (H₁ :: N).length := by
      simp only [List.length_cons]
      omega
    have ha' : a' (i + 1) = some j := by
      rw [← w898550 i hi]
      exact hj
    have h2 := (w118422 i hi).2 j hj
    have w547959 : (N[i]'hi).ideal ⟨U', hU'⟩ = Ideal.span {c'.v724479 j} := by
      have h3 := c'.w301477 hU' (N[i]'hi) {j} h2
      rwa [Finset.coe_singleton, Set.image_singleton] at h3
    refine w087172 (N[i]'hi) hU' w181987 ?_
    rw [w547959, Ideal.span_le, Set.singleton_subset_iff]
    exact w973036 (i + 1) w640915 j ha'
  obtain ⟨V, w245832, hxV, w691811⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (show x ∈ U' ⊓ U₁ ⊓ U₂ ⊓ W₂ from ⟨⟨⟨w181987, w240482⟩, w301205⟩, w109278⟩)
  have hV : IsAffineOpen V := w245832
  have hVU' : V ≤ U' := le_trans w691811 (le_trans inf_le_left (le_trans inf_le_left inf_le_left))
  have w107286 : V ≤ U₁ := le_trans w691811 (le_trans inf_le_left (le_trans inf_le_left inf_le_right))
  have w222853 : V ≤ U₂ := le_trans w691811 (le_trans inf_le_left inf_le_right)
  have w506602 : V ≤ W₂ := le_trans w691811 inf_le_right
  have w086769 : w360251 H₁ V = (c'.v243971 hVU').w230504 {j₀} :=
    w575961 hVU' c' H₁ {j₀} w946876
  have w833458 : w732501 (c'.v243971 hVU') γ N := by
    intro i hi
    refine ⟨?_, ?_⟩
    · intro hnone
      exact w723250 (N[i]'hi) hVU' ((w118422 i hi).1 hnone)
    · intro j hj
      exact w575961 hVU' c' (N[i]'hi) {j} ((w118422 i hi).2 j hj)
  obtain ⟨g, hg⟩ : ∃ g : Γ(X, V), H₂.ideal ⟨V, hV⟩ = Ideal.span {g} := by
    refine ⟨(X.presheaf.map (homOfLE w506602).op).hom f₂, ?_⟩
    have h2 := w483822 H₂ hW₂ hV w506602 ({f₂} : Set Γ(X, W₂)) w305162
    rwa [Set.image_singleton] at h2
  obtain ⟨w083718, w349234, w387104⟩ :=
    w120001 hV (c'.v243971 hVU') hxV N γ
      H₂ g w833458 w570326 (w004066.2 x) hg w551425 w254376
  have w893819 :
      w666417 hV (c'.v243971 hVU') w083718 g ∉ (hV.primeIdealOf ⟨x, hxV⟩).asIdeal := w387104
  obtain ⟨c'', w643774, w498146, hpd⟩ : ∃ c'' : w624375 p V n',
      c''.v724479 j₀ = (c'.v243971 hVU').v724479 j₀ ∧
      (∀ j : Fin n', (∃ i : ℕ, i < N.length ∧ γ i = some j) →
        c''.v724479 j = (c'.v243971 hVU').v724479 j) ∧
      w666417 hV c'' j₀ g ∉ (hV.primeIdealOf ⟨x, hxV⟩).asIdeal := by
    by_cases h0 : w666417 hV (c'.v243971 hVU') j₀ g ∈
        (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
    · have w713276 : j₀ ≠ w083718 := by
        intro hh
        rw [hh] at h0
        exact w893819 h0
      obtain ⟨c'', -, w927624, hderiv, -⟩ :=
        w638518 hV (c'.v243971 hVU') j₀ w083718 w713276 (1 : k)
      refine ⟨c'', w927624 j₀ w713276, ?_, ?_⟩
      · rintro j ⟨i, hi, w183926⟩
        refine w927624 j ?_
        intro w080892
        exact w349234 i hi (by rw [w183926, w080892])
      · rw [hderiv g, map_one, one_mul]
        intro hmem
        apply w893819
        have heq : w666417 hV (c'.v243971 hVU') w083718 g
            = w666417 hV (c'.v243971 hVU') j₀ g
              - (w666417 hV (c'.v243971 hVU') j₀ g
                 - w666417 hV (c'.v243971 hVU') w083718 g) := by ring
        rw [heq]
        exact Submodule.sub_mem _ h0 hmem
    · exact ⟨c'.v243971 hVU', rfl, fun j _ => rfl, h0⟩
  have w189651 : w360251 H₁ V = c''.w230504 {j₀} :=
    w613143 hV (c'.v243971 hVU') c'' j₀ w643774 H₁ w086769
  have w861540 : w732501 c'' γ N := by
    intro i hi
    refine ⟨(w833458 i hi).1, ?_⟩
    intro j hj
    exact w613143 hV (c'.v243971 hVU') c'' j
      (w498146 j ⟨i, hi, hj⟩) (N[i]'hi) ((w833458 i hi).2 j hj)
  obtain ⟨V', hV', w527709, w074868, c₂, w975328, w119827⟩ :=
    w441197 hV c'' hxV j₀ g hpd
  have w585911 : w360251 H₁ V' = (c''.v243971 w527709).w230504 {j₀} :=
    w575961 w527709 c'' H₁ {j₀} w189651
  have w207305 : H₁.ideal ⟨V', hV'⟩ = Ideal.span {(c''.v243971 w527709).v724479 j₀} := by
    have h1 := (c''.v243971 w527709).w301477 hV' H₁ {j₀} w585911
    rwa [Finset.coe_singleton, Set.image_singleton] at h1
  have w233533 : H₂.ideal ⟨V', hV'⟩ = Ideal.span {c₂.v724479 j₀} := by
    have h2 := w483822 H₂ hV hV' w527709 ({g} : Set Γ(X, V)) hg
    rw [Set.image_singleton] at h2
    rw [h2, w975328]
  have w385987 : w360251 H₂ V' = c₂.w230504 {j₀} := by
    refine w171447 hV' c₂ H₂ {j₀} ?_
    rw [w233533, Finset.coe_singleton, Set.image_singleton]
  have w228601 : w692866 k p A μ (c''.v243971 w527709) j₀ := by
    rw [w945913 k p A μ hV' (c''.v243971 w527709) j₀]
    have h1 : H₁.ideal ⟨V', hV'⟩ ≤ (w054139 k p A μ).ideal ⟨V', hV'⟩ :=
      w423478 k p H₁ (w054139 k p A μ) hU₁ hV'
        (le_trans w527709 w107286) hM₁
    refine h1 ?_
    rw [w207305]
    exact Ideal.mem_span_singleton_self _
  have w843994 : w692866 k p A μ c₂ j₀ := by
    rw [w945913 k p A μ hV' c₂ j₀]
    have h1 : H₂.ideal ⟨V', hV'⟩ ≤ (w054139 k p A μ).ideal ⟨V', hV'⟩ :=
      w423478 k p H₂ (w054139 k p A μ) hU₂ hV'
        (le_trans w527709 w222853) hM₂
    refine h1 ?_
    rw [w233533]
    exact Ideal.mem_span_singleton_self _
  have w266764 : (X.presheaf.germ V' x w074868).hom ((c''.v243971 w527709).v724479 j₀)
      ∈ IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) := by
    have hmem : (c''.v243971 w527709).v724479 j₀ ∈ H₁.ideal ⟨V', hV'⟩ := by
      rw [w207305]
      exact Ideal.mem_span_singleton_self _
    have h2 := w733985 H₁ x ⟨V', hV'⟩ w074868 hmem
    exact (w049242 H₁ x).mp w193145 h2
  have w019277 : (X.presheaf.germ V' x w074868).hom (c₂.v724479 j₀)
      ∈ IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) := by
    have hmem : c₂.v724479 j₀ ∈ H₂.ideal ⟨V', hV'⟩ := by
      rw [w233533]
      exact Ideal.mem_span_singleton_self _
    have h2 := w733985 H₂ x ⟨V', hV'⟩ w074868 hmem
    exact (w049242 H₂ x).mp w551425 h2
  have w160903 : ∀ j : Fin n', j ≠ j₀ → c₂.v724479 j = (c''.v243971 w527709).v724479 j := by
    intro j hj
    rw [w119827 j hj, w624375.w415454 c'' w527709 j]
  have w720296 : ∀ i : ℕ, ∀ hi : i < N.length,
      (γ i = none → w360251 (N[i]'hi) V' = ⊤) ∧
        ∀ j : Fin n', γ i = some j →
          w360251 (N[i]'hi) V' = (c''.v243971 w527709).w230504 {j} := by
    intro i hi
    refine ⟨fun hn => w723250 (N[i]'hi) w527709 ((w861540 i hi).1 hn), ?_⟩
    intro j hj
    exact w575961 w527709 c'' (N[i]'hi) {j} ((w861540 i hi).2 j hj)
  exact ⟨V', hV', w074868, n', c''.v243971 w527709, c₂, γ, j₀, w585911, w385987, w228601, w843994,
    w266764, w019277, w160903, w720296, w570326, w483976⟩

end Compare

end w947660
