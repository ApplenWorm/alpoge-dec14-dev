import P.M55803

noncomputable section

namespace w439130.w824234

open MvPolynomial V.w052580 V.w618655

namespace w124432

lemma w820787 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : ℕ → R) (p : v107705) :
    φ (p.val x) = p.val (φ ∘ x) := by
  simp only [v107705.val, map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun m _ => ?_
  obtain ⟨b, l⟩ := m
  cases b <;> simp [map_list_prod, List.map_map]

lemma w757863 {R : Type} [Zero R] (n : ℕ) (y : ℕ → R) (j : ℕ) :
    v918387 (List.range n) y j = if j < n then y j else 0 := by
  by_cases h : j < n <;> simp [v918387, List.getD_eq_getElem?_getD, h]

lemma w867021 {R : Type} [Zero R] (T : List ℕ) (y : ℕ → R) (j : ℕ) :
    v918387 T y j = if h : j < T.length then y (T.get ⟨j, h⟩) else 0 := by
  by_cases h : j < T.length <;> simp [v918387, List.getD_eq_getElem?_getD, h]

def v185148 (N : ℕ) (U : v107705) : MvPolynomial (Fin N) ℤ := U.val fun j => if h : j < N then X ⟨j, h⟩ else 0

def ev (N : ℕ) (U : v107705) (η : ℕ → ℂ) : ℂ := U.val (v918387 (List.range N) η)

lemma w850307 {R : Type} [CommRing R] (n : ℕ) (w : Fin n → R) (U : v107705) :
    aeval w (v185148 n U) = U.val fun j => if h : j < n then w ⟨j, h⟩ else 0 := by
  have := w820787 (aeval w).toRingHom (fun j => if h : j < n then (X ⟨j, h⟩ : MvPolynomial (Fin n) ℤ) else 0) U
  refine this.trans (congrArg (fun y => v107705.val y U) (funext fun j => ?_))
  by_cases h : j < n <;> simp [h]

lemma w834442 (n : ℕ) (U : v107705) :
    rename Fin.val (v185148 n U) = U.val (v918387 (List.range n) (X : ℕ → MvPolynomial ℕ ℤ)) := by
  have := w820787 (rename (R := ℤ) (Fin.val : Fin n → ℕ)).toRingHom
    (fun j => if h : j < n then (X ⟨j, h⟩ : MvPolynomial (Fin n) ℤ) else 0) U
  refine this.trans (congrArg (fun y => v107705.val y U) (funext fun j => ?_))
  by_cases h : j < n <;> simp [h, w757863]

lemma w362701 (N : ℕ) (U : v107705) (η : ℕ → ℂ) : ev N U η = aeval (fun i : Fin N => η i) (v185148 N U) := by
  rw [w850307]
  unfold ev
  congr 1
  funext j
  by_cases h : j < N <;> simp [h, w757863]

lemma w482329 {N : ℕ} {η x : ℕ → ℂ} (h : w098372 N η x) (U : v107705) (hU : ev N U η = 0) : ev N U x = 0 := by
  rw [w362701] at hU ⊢; exact h _ hU

lemma w755503 {N : ℕ} {a b c : ℕ → ℂ} (h₁ : w098372 N a b) (h₂ : w098372 N b c) : w098372 N a c :=
  fun f hf => h₂ f (h₁ f hf)

lemma w124476 (σ : ℂ →+* ℂ) {N : ℕ} (w : Fin N → ℂ) (f : MvPolynomial (Fin N) ℤ) :
    σ (aeval w f) = aeval (σ ∘ w) f := by
  induction f using MvPolynomial.induction_on <;> simp_all

lemma w316793 {N : ℕ} {η x : ℕ → ℂ} (σ : ℂ →+* ℂ) (h : ∀ i < N, σ (η i) = x i) : w098372 N x η := by
  intro f hf
  have h' : (σ ∘ fun i : Fin N => η i) = fun i : Fin N => x i := funext fun i => h i i.2
  rw [← h', ← w124476] at hf
  exact σ.injective (hf.trans (map_zero σ).symm)

lemma w989782 {T : List ℕ} {N : ℕ} (hT : ∀ i ∈ T, i < N) {η η' : ℕ → ℂ} (h : ∀ i < N, η i = η' i) :
    v918387 T η = v918387 T η' := by
  funext l; unfold v918387; congr 1; exact List.map_congr_left fun i hi => h i (hT i hi)

lemma w829623 (c : w838412) {N : ℕ} {T : List ℕ} (hT : ∀ i ∈ T, i < N) {η η' : ℕ → ℂ}
    (h : ∀ i < N, η i = η' i) (w573381 : c.v225906 N T η) : c.v225906 N T η' := by
  have h1 := w989782 hT h
  have h2 := w989782 (T := List.range N) (fun i hi => List.mem_range.1 hi) h
  have hc : c.v724479 N T η = c.v724479 N T η' := by funext j; unfold w838412.v724479; rw [h1, h2]
  have hs : c.v739766 N T η = c.v739766 N T η' := by funext l j; unfold w838412.v739766; rw [hc, h1]
  have hf : c.v489398 N T η = c.v489398 N T η' := by funext i; unfold w838412.v489398; rw [hc]
  have hm : c.v015178 N T η = c.v015178 N T η' := by funext b I; unfold w838412.v015178; rw [hs, hc]
  unfold w838412.v225906 at w573381 ⊢
  rw [h1, hc, hf, hm] at w573381
  obtain ⟨a1, a2, a3, w560602, w531508, w142267, a7⟩ := w573381
  exact ⟨a1, a2, a3, w560602, fun i hi => by rw [← h i hi]; exact w531508 i hi, w142267, a7⟩

lemma w747102 (hD : w717639) (hV : w839236) (c : w838412) {N : ℕ} {T : List ℕ}
    (hT : ∀ i ∈ T, i < N) {η x : ℕ → ℂ} (σ : ℂ →+* ℂ) (h : ∀ i < N, σ (η i) = x i) (w573381 : c.v225906 N T η) :
    c.v225906 N T x :=
  w829623 c hT h (hD.map hV.1.1 ((N, T), c) η σ w573381)

lemma w105432 (hC : w323431) (hB : w450958) {s : ℕ} {T : List ℕ} {x : ℕ → ℂ} (D : v107705)
    (hs : size D ≤ s) (h0 : D.val (v918387 (List.range T.length) (X : ℕ → MvPolynomial ℕ ℤ)) ≠ 0)
    (hz : D.val (v918387 T x) = 0) : w371575 s T x := by
  refine ⟨v185148 T.length D, fun hp => h0 ?_, (hB _ Unit _ _ _ 0).1 hs (hC.bounded D _ fun i => ?_), ?_⟩
  · rw [← w834442, hp, map_zero]
  · by_cases h : i < T.length
    · exact Or.inr ⟨⟨i, h⟩, by simp [h]⟩
    · exact Or.inl (by simp [h])
  · rw [w850307]
    refine (congrArg (fun y => v107705.val y D) (funext fun j => ?_)).trans hz
    rw [w867021]

lemma w347242 {α β : Type} (S : List α) (p : α → β → Prop) (h : ∀ a ∈ S, ∃ b, p a b) :
    ∃ B : List β, (∀ b ∈ B, ∃ a ∈ S, p a b) ∧ ∀ a ∈ S, ∃ b ∈ B, p a b := by
  induction S with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons a S ih =>
    obtain ⟨b, hb⟩ := h a (List.mem_cons_self ..)
    obtain ⟨B, h1, h2⟩ := ih fun a' ha' => h a' (List.mem_cons_of_mem _ ha')
    refine ⟨b :: B, fun b' hb' => ?_, fun a' ha' => ?_⟩
    · rcases List.mem_cons.1 hb' with rfl | hb'
      · exact ⟨a, List.mem_cons_self .., hb⟩
      · obtain ⟨a', ha', h'⟩ := h1 b' hb'
        exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩
    · rcases List.mem_cons.1 ha' with rfl | ha'
      · exact ⟨b, List.mem_cons_self .., hb⟩
      · obtain ⟨b', hb', h'⟩ := h2 a' ha'
        exact ⟨b', List.mem_cons_of_mem _ hb', h'⟩

end w124432

end w439130.w824234
