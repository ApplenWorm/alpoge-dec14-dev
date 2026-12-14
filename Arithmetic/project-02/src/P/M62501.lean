import P.M92955
import P.M03498

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section

variable {L Ω K W σ : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] [AddCommGroup W] [Module K W]
  [IsAlgClosed K] {o : w078915 σ} {G : Finset W} {e : Basis σ K W} {M : σ → v445937 K} {E E' : v445937 K} {i : σ}

variable (L Ω o G e M E i) in
def w588642 : Prop := ∃ H : Finset W, (∀ h ∈ H, (∀ j, w790937 o i j → e.repr h j = 0) ∧ ∀ V, Over L Ω V →
  h ∈ v509008 V (v115716 E V) (G : Set W)) ∧ w534867 (H.image (e.repr · i)) ∧ w694117 L Ω (v510590 K (H.image (e.repr · i))) (M i + E)

theorem w588642.mul (h : w588642 L Ω o G e M E i) {R : Finset K} (nR : w534867 R) (s : w694117 L Ω E' (E + v510590 K R)) :
    w588642 L Ω o G e M E' i := by
  obtain ⟨H, h1, h2, h3⟩ := h
  have e1 : (R • H).image (e.repr · i) = R * H.image (e.repr · i) := by
    ext a
    simp only [Finset.mem_image, Finset.mem_smul, Finset.mem_mul]
    constructor
    · rintro ⟨_, ⟨r, hr, h, hh, rfl⟩, rfl⟩
      exact ⟨r, hr, _, ⟨h, hh, rfl⟩, by simp⟩
    · rintro ⟨r, hr, _, ⟨h, hh, rfl⟩, rfl⟩
      exact ⟨_, ⟨r, hr, h, hh, rfl⟩, by simp⟩
  refine ⟨R • H, fun w hw => ?_, e1 ▸ nR.mul h2, fun V hV => ?_⟩
  · obtain ⟨r, hr, h, hh, rfl⟩ := Finset.mem_smul.mp hw
    refine ⟨fun j hj => by simp [(h1 h hh).1 j hj], fun V hV => v981480 r ?_ ((h1 h hh).2 V hV)⟩
    rw [s V hV, w962835, mul_comm]
    exact mul_le_mul' le_rfl (w356637 nR V hr)
  · rw [e1, w633515 nR h2, h3 V hV, w962835, w962835, s V hV, w962835, mul_comm, mul_assoc]

theorem w253733 (hc : v887503 L Ω o G e M) (i : σ) {G' : Finset W} {S : Finset K} (h : ∀ V γ w, w ∈ v509008 V γ (G' : Set W) ↔
    w ∈ Submodule.span K (e '' {j | ¬w790937 o i j}) ∧ w ∈ v509008 V (γ * v115716 (v510590 K S) V) (G : Set W)) :
    w588642 L Ω o G e M (v510590 K S) i := by
  have h1 : ∀ g ∈ G', (∀ j, w790937 o i j → e.repr g j = 0) ∧ ∀ V, g ∈ v509008 V (v115716 (v510590 K S) V) (G : Set W) := fun g hg =>
    ⟨fun j hj => by
      by_contra hn
      exact e.mem_span_image.mp ((h ⊤ 1 g).mp (w033197 hg)).1 (Finsupp.mem_support_iff.mpr hn) hj,
    fun V => by simpa using ((h V 1 g).mp (w033197 hg)).2⟩
  have ge : ∀ V, Over L Ω V → ∀ γ, (∀ g ∈ G', V.valuation (e.repr g i) ≤ γ) → v115716 (M i + v510590 K S) V ≤ γ := by
    intro V hV γ hγ
    obtain ⟨a, -, ha⟩ := w828199 (M i) V
    obtain ⟨u, -, hu⟩ := w828199 (v510590 K S) V
    obtain ⟨z, hz, hm⟩ := ((hc i).2 V hV a).mpr ha.le
    have z0 : e.repr z i = 0 := by
      by_contra hn
      exact w790937.v544266 o i (e.mem_span_image.mp hz (Finsupp.mem_support_iff.mpr hn))
    have := (h V 1 (u • (a • e i + z))).mpr ⟨Submodule.smul_mem _ _ (add_mem (Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, w790937.v544266 o i, rfl⟩)) (Submodule.span_mono (Set.image_mono fun j hj h' =>
        w790937.v544266 o i (w790937.trans h' hj)) hz)), v981480 u (by simp [hu]) hm⟩
    have := v522662 (γ' := γ) (by rintro _ ⟨g, hg, rfl⟩; exact hγ g hg) (v501117 (e.coord i) this)
    rw [w962835, ← ha, ← hu, mul_comm]
    simpa [z0] using this
  have n : w534867 (G'.image (e.repr · i)) := by
    by_contra hn
    refine (w849682 _ _).not_ge (ge ⊤ w109430 0 fun g hg => ?_)
    by_contra h0
    exact hn ⟨_, Finset.mem_image_of_mem _ hg, fun e0 => h0 (by simp [e0])⟩
  refine ⟨G', fun g hg => ⟨(h1 g hg).1, fun V _ => (h1 g hg).2 V⟩, n, fun V hV => le_antisymm ?_
    (ge V hV _ fun g hg => w356637 n V (Finset.mem_image_of_mem _ hg))⟩
  obtain ⟨s, hs, w410163⟩ := w859990 (K := K) n V
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨u, u0, hu⟩ := w828199 (v510590 K S) V
  have := ((hc i).2 V hV (u⁻¹ * e.repr g i)).mp ⟨u⁻¹ • (g - e.repr g i • e i), Submodule.smul_mem _ _
    (e.mem_span_image.mpr fun j hj => ?_), ?_⟩
  · rw [← w410163, w962835, ← hu, mul_comm]
    rwa [map_mul, map_inv₀, inv_mul_le_iff₀ (hu ▸ w849682 _ V)] at this
  · have hj := Finsupp.mem_support_iff.mp hj
    have ne : j ≠ i := by rintro rfl; simp at hj
    refine (w790937.v333875 o ne).resolve_right fun hb => hj ?_
    simp [(h1 g hg).1 j hb, ne]
  · rw [mul_smul, ← smul_add, add_sub_cancel]
    exact v981480 _ (by rw [map_inv₀, hu, inv_mul_cancel₀ (w781220 _ V)]) ((h1 g hg).2 V)

omit [IsAlgClosed K] in
theorem w857282 (h : ∀ i, w588642 L Ω o G e M E i) : ∃ H : σ → Finset (σ →₀ K), w638417 L Ω o G e M E H := by
  choose H h1 h2 using h
  refine ⟨fun i => (H i).image e.repr, fun i => ⟨fun w hw => ?_, by rw [Finset.image_image]; exact h2 i⟩⟩
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hw
  refine ⟨(h1 i g hg).1, fun V hV => ?_⟩
  have : (e.repr g).sum (fun j a => algebraMap K K a • e j) = g := e.linearCombination_repr g
  rw [this]
  exact (h1 i g hg).2 V hV

theorem w120844 {J : Type} (q : J → List K) (h : ∀ j, w345138 Ω (q j)) (s : Finset J) : ∃ l : List K, w345138 Ω l ∧
    ∀ j ∈ s, ∃ Q : Finset K, w534867 Q ∧ w694117 L Ω (w709880 K l) (w709880 K (q j) + v510590 K Q) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by simp [w345138], by simp⟩
  | insert k s _ ih =>
    obtain ⟨l, h1, h2⟩ := ih
    refine ⟨q k ++ l, fun u hu => (List.mem_append.mp hu).elim (h k u) (h1 u), fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · obtain ⟨Q, n, s⟩ := w565869 (L := L) (Ω := Ω) (K := K) l
      exact ⟨Q, n, fun V hV => by rw [w778945, w962835, w962835, s V hV]⟩
    · obtain ⟨Q, n, s⟩ := w565869 (L := L) (Ω := Ω) (K := K) (q k)
      obtain ⟨Q', n', s'⟩ := h2 j hj
      exact ⟨Q * Q', n.mul n', fun V hV => by
        rw [w778945, w962835, w962835, s V hV, s' V hV, w962835, w633515 n n', mul_left_comm]⟩

end

theorem w158430 : w506178 := by
  intro w819823 w113497 w027095 hSub L Ω K _ _ _ _ _ t x ht hx B hB W σ _ _ _ o G e M hc o' M' hc' X
  have := hx.closed
  have := Module.Finite.of_basis e
  have hF := w819823 L Ω K t x ht hx B hB
  have one : ∀ (o : w078915 σ) M, v887503 L Ω o G e M → ∀ i, ∃ q : List K, w345138 Ω q ∧ ∀ (l : List K) (Q : Finset K), w534867 Q →
      w694117 L Ω (w709880 K l) (w709880 K q + v510590 K Q) → w588642 L Ω o G e M (X + w709880 K (x :: l)) i ∧
        0 < B (v892529 K t) (M i + (X + w709880 K (x :: l))) := fun o M hc i => by
    obtain ⟨G', S, -, h⟩ := hSub L Ω K t x ht hx W G (.span K (e '' {j | ¬w790937 o i j}))
    obtain ⟨P, T, w716020, w905124, s⟩ := w027095 L Ω K t x ht hx (X - v510590 K S)
    obtain ⟨q, R, h1, nR, s'⟩ := w113497 L Ω K t x ht hx K x rfl T w905124
    refine ⟨q, h1, fun l Q w824767 s'' => ?_⟩
    have a : w588642 L Ω o G e M (X + w709880 K l) i := (w253733 hc i h).mul ((w716020.mul nR).mul w824767) fun V hV => by
      have := s V hV
      rw [w247293, w247293, div_eq_div_iff (w781220 _ V) (w781220 _ V)] at this
      rw [w962835, s'' V hV, w962835, s' V hV, w962835, w962835, w633515 (w716020.mul nR) w824767, w633515 w716020 nR, ← mul_assoc,
        ← mul_assoc, this]
      ac_rfl
    have e1 : X + w709880 K (x :: l) = X + w709880 K l + v510590 K ({1, x} : Finset K) := by rw [w504504]; abel
    refine ⟨a.mul (w556082 x) fun V _ => by rw [e1], ?_⟩
    obtain ⟨H, -, n, s⟩ := a
    have := hF.2.2.2.2 _ (s.v957874.symm.w243037 (w583926 n))
    rw [e1, ← add_assoc, map_add, hF.2.2.1]
    linarith
  choose q w087246 w105579 using one o M hc
  choose q' w255098 w344523 using one o' M' hc'
  obtain ⟨l, h1, h2⟩ := w120844 (L := L) (Sum.elim q q') (by rintro (j | j); exacts [w087246 j, w255098 j]) Finset.univ
  have a := fun i => (h2 (.inl i) (Finset.mem_univ _)).elim fun Q h => w105579 i l Q h.1 h.2
  have a' := fun i => (h2 (.inr i) (Finset.mem_univ _)).elim fun Q h => w344523 i l Q h.1 h.2
  obtain ⟨H, hH⟩ := w857282 fun i => (a i).1
  obtain ⟨H', w837062⟩ := w857282 fun i => (a' i).1
  exact ⟨x :: l, H, H', fun u hu => (List.mem_cons.mp hu).elim
    (fun h => w581554 (F := K) hx rfl u (by simp [h])) (h1 u), hH, w837062, fun i => ⟨(a i).2, (a' i).2⟩⟩

theorem w871533 : w717391 := by
  intro ⟨hC, _⟩ w667848 w922230 L Ω K _ _ _ _ _ t x ht hx B hB W σ _ _ _ o G e M hc o' M' hc' X
  have := hx.closed
  obtain ⟨l, H, H', w222759, hH, w837062, hd⟩ := w922230 L Ω K t x ht hx B hB W σ o G e M hc o' M' hc' X
  obtain ⟨F₀, hF, hxF, hS⟩ := w667848 L Ω K t x ht hx (l.toFinset ∪ Finset.univ.biUnion fun i =>
    (H i ∪ H' i).biUnion fun h => Finset.univ.image h)
  obtain ⟨F, _, _, _, _, _, d, d0, hd'⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra Ω F) (_ : Algebra F K)
      (_ : IsScalarTower Ω F K) (_ : w030724 Ω F) (d : K → F), d 0 = 0 ∧ ∀ a ∈ F₀, algebraMap F K (d a) = a :=
    ⟨F₀, _, _, _, inferInstance, hF, fun a => if h : a ∈ F₀ then ⟨a, h⟩ else 0, by simp; rfl, fun a h => by simp [h]⟩
  have hl : ∀ u ∈ l, u ∈ F₀ := fun u hu => hS u (by simp [hu])
  have sp : ∀ V, v115716 (X + w709880 K (l.map d)) V = v115716 (X + w709880 K l) V := fun V => by
    rw [w962835, w962835]
    congr 1
    clear hS hd hH w837062 w222759
    induction l with
    | nil => rfl
    | cons u l ih =>
      rw [List.map_cons, w504504, w504504, w962835, w962835, w538253, w538253, hd' u (hl u (by simp)),
        ih fun v w573381 => hl v (by simp [w573381])]
      rfl
  have key : ∀ (o : w078915 σ) M (H : σ → Finset (σ →₀ K)), w638417 L Ω o G e M (X + w709880 K l) H →
      (∀ i, ∀ h ∈ H i, ∀ j, h j ∈ F₀) → (∀ i, 0 < B (v892529 K t) (M i + (X + w709880 K l))) →
      ∃ H₁ : σ → Finset (σ →₀ F), w638417 L Ω o G e M (X + w709880 K (l.map d)) H₁ ∧
        ∀ i, 0 < (w269440 Ω ((H₁ i).image (· i))).v957260 := fun o M H hH hm hd => by
    have n : ∀ i, w534867 (((H i).image (Finsupp.mapRange d d0)).image (· i)) := fun i => by
      obtain ⟨_, hs, h0⟩ := (hH i).2.1
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hs
      refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hh), fun e0 => h0 ?_⟩
      rw [← hd' _ (hm i h hh i), show d (h i) = 0 from e0, map_zero]
    have s : ∀ i, w694117 L Ω (v510590 K (((H i).image (Finsupp.mapRange d d0)).image (· i))) (M i + (X + w709880 K l)) :=
      fun i V hV => by
        rw [← (hH i).2.2 V hV, w451786 (n i), w451786 (hH i).2.1, Finset.sup_image, Finset.sup_image, Finset.sup_image]
        exact Finset.sup_congr rfl fun h hh => congrArg V.valuation (hd' _ (hm i h hh i))
    refine ⟨fun i => (H i).image (Finsupp.mapRange d d0), fun i => ⟨fun w hw => ?_, n i, fun V hV => by
      rw [s i V hV, w962835, w962835 (M i), sp]⟩, fun i => ?_⟩
    · obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hw
      refine ⟨fun j hj => by simp [((hH i).1 h hh).1 j hj, d0], fun V hV => ?_⟩
      rw [Finsupp.sum_mapRange_index (by simp), sp, Finsupp.sum_congr (g2 := fun j a => algebraMap K K a • e j)
        fun j _ => by rw [hd' _ (hm i h hh j)]; rfl]
      exact ((hH i).1 h hh).2 V hV
    · have f := (hB.w482450 F (d x) (hd' x hxF) _ _ (n i).v164908).fibre
      have p := mul_pos (one_pos.trans_le (v625252 hC hx (hd' x hxF))) (hd i)
      rw [← (s i).v957874.right hB, v510590, f] at p
      exact_mod_cast p
  obtain ⟨H₁, a1, a2⟩ := key o M H hH (fun i h hh j => hS _ (by simp; exact .inr ⟨i, h, .inl hh, j, rfl⟩))
    fun i => (hd i).1
  obtain ⟨H₂, w747348, w583709⟩ := key o' M' H' w837062 (fun i h hh j => hS _ (by simp; exact .inr ⟨i, h, .inr hh, j, rfl⟩))
    fun i => (hd i).2
  refine ⟨F, _, _, _, inferInstance, inferInstance, d x, l.map d, H₁, H₂, hd' x hxF, fun u hu c e0 => ?_, a1, w747348, fun i => ⟨a2 i, w583709 i⟩⟩
  obtain ⟨v, w573381, rfl⟩ := List.mem_map.mp hu
  exact w222759 v w573381 c (by rw [← hd' v (hl v w573381), e0, ← IsScalarTower.algebraMap_apply])

end w439130.w893729.w657597
