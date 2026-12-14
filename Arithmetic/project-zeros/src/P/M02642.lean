module
public import P.M09698
public import P.M41127
public import P.M38826
public import P.M62551
public import P.M89781
public import P.M74183
public import P.M17797
public import P.M26091
public import P.M68071
public import P.M59184
public import P.M73837
public import P.M94857
public import P.M74690
public import P.M81169

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w098394

open w883580 w357961 w357961.w080701 w903466 w920300.v193216.w774468

variable {w : w883580.w178017}

section Split

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} {Γ : Type} [Fintype Γ]

def w499605 (α : σ) : ((∀ β, ZMod (q β)) × Γ) ≃ ((∀ β : {β // β ≠ α}, ZMod (q β)) × (ZMod (q α) × Γ)) where
  toFun p := (fun β => p.1 β.1, (p.1 α, p.2))
  invFun r := (fun β => if h : β = α then h ▸ r.2.1 else r.1 ⟨β, h⟩, r.2.2)
  left_inv p := by
    ext β
    · by_cases h : β = α
      · subst h; simp
      · simp [h]
    · rfl
  right_inv r := by
    ext β
    · simp [β.2]
    · simp
    · rfl

end Split

section Step

variable {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
  {Γ Θ : Type} [Fintype Γ] [Fintype Θ]

private theorem w685635 {𝒦 : Set w.A.M.F} (w209780 : w062227 𝒦) (α : σ) (u : σ → w.A.M.F)
    (hu : ∀ β, u β ∈ 𝒦) : w381257 Finset.univ u = u α ⊞₂ w381257 (Finset.univ.erase α) u := by
  rw [← Finset.insert_erase (Finset.mem_univ α)]
  rw [w665105 w209780 (Finset.notMem_erase α _) (fun i _ => hu i)]
  rw [Finset.insert_erase (Finset.mem_univ α)]

omit [Fintype σ] in
private theorem w681315 {𝒦 : Set w.A.M.F} (w209780 : w062227 𝒦) {Δ : Type} {Z : w131897 → Δ} (s : Finset σ)
    (u : σ → w.A.M.F) (hu : ∀ β, u β ∈ 𝒦) (hf : ∀ β ∈ s, v050344 Z (u β)) : v050344 Z (w381257 s u) := by
  induction s using Finset.induction_on with
  | empty => rw [w715694]; exact v887503.w918122 Z
  | insert a s ha ih =>
    rw [w665105 w209780 ha (fun i _ => hu i)]
    exact w181844.w005887 (hf a (Finset.mem_insert_self a s)) (ih fun β hβ => hf β (Finset.mem_insert_of_mem hβ))

omit [Fintype σ] [DecidableEq σ] in
private theorem w454543 {𝒦 : Set w.A.M.F} (w209780 : w062227 𝒦) (hN : ∀ y ∈ 𝒦, w521195 y) (s : Finset σ)
    (u : σ → w.A.M.F) (hu : ∀ β, u β ∈ 𝒦) : w521195 (w381257 s u) :=
  hN _ (w062227.w298875 w209780 fun i _ => hu i)

theorem w313369 (K : ∀ α, w889322 w (ZMod (q α))) (α : σ) {a : ℕ → ℝ → ℝ≥0} (J : w.w514595 sc (q α) a)
    (hK : (K α).Y = J.Y) (c : Γ → Θ) (hcard : (Fintype.card Θ : ℝ) ≤ Real.exp sc.T) (κ : Θ → ℤ)
    {U U' : w131897 → ∀ β, ZMod (q β)} {X : w131897 → Γ} (hUX : w369767 (v908891 U X)) (w983343 : w369767 (v908891 U' X))
    (w789555 : ∀ o β, β ≠ α → U' o β = U o β) {p : ℝ} (hp : p ≤ 1 / 4)
    (w120650 : v780494 (fun o => w136914 (fun o => U' o α) o ≠
      w136914 (fun o => U o α + ((κ (c (X o)) : ℤ) : ZMod (q α))) o) ≤ p)
    (w069565 : v780494 (fun o => w136914 (fun o => U o α + ((κ (c (X o)) : ℤ) : ZMod (q α))) o ≠
      κ (c (X o)) + w136914 (fun o => U o α) o) ≤ sc.τ / 4) :
    dist ((w889322.v361912 K).Y U ⊞₂ w851296 w.A.tow058570 (fun o => c (X o)))
      ((w889322.v361912 K).Y U' ⊞₂ w851296 w.A.tow058570 (fun o => c (X o))) ≤
      50 * sc.e + (20 * sc.e + 20 * w176568 (2 * p + 2 * sc.τ) sc.T) := by
  classical
  set V : w131897 → ZMod (q α) := fun o => U o α + ((κ (c (X o)) : ℤ) : ZMod (q α)) with w885043
  set F : w.A.M.F := w851296 w.A.tow058570 (fun o => c (X o)) with w517647
  obtain ⟨hU, hX, w496256⟩ := w250976.1 hUX
  obtain ⟨hU', -, -⟩ := w250976.1 w983343
  obtain ⟨hUc, w969483⟩ := (w834876 (E := fun β o => U o β)).1 hU
  obtain ⟨w346357, w588347⟩ := (w834876 (E := fun β o => U' o β)).1 hU'
  have w463637 : w369767 (v908891 (fun o => U o α) X) :=
    w250976.2 ⟨hUc α, hX, w496256.mono (fun _ _ h => by rw [h]) (fun _ _ h => h)⟩
  have hV : w369767 V := w369767.v206528 (w369767.w153800 w463637 (fun x => ((κ (c x) : ℤ) : ZMod (q α))))
  set Z : w131897 → ∀ β : {β // β ≠ α}, ZMod (q β) := fun o β => U o β.1 with w508491
  set Z' : w131897 → ZMod (q α) × Γ := v908891 (fun o => U o α) X with w548958
  have w517611 : Indep Z Z' := by
    have h := w369767.comp hUX (w546029 (w499605 (q := q) (Γ := Γ) α))
    exact (w250976.1 h).2.2
  have w656899 : Loc fun o => c (X o) := Loc.comp hX.1 c
  have w190356 : v050344 Z' F := v050344.mono (w866599 w656899) (fun o o' h => by
    simp only [w548958, v908891, Prod.mk.injEq] at h; simp only [h.2])
  have w073787 : v050344 Z' (J.Y fun o => U o α) := v050344.mono (J.fix _ (hUc α)) (fun o o' h => by
    simp only [w548958, v908891, Prod.mk.injEq] at h; exact h.1)
  have w014727 : v050344 Z' (J.Y V) := v050344.mono (J.fix _ hV) (fun o o' h => by
    simp only [w548958, v908891, Prod.mk.injEq] at h; simp only [w885043, h.1, h.2])
  obtain ⟨𝒦, w209780, hmem, hN⟩ := w525773 (W := w.A.tow058570) w969483
    (x := fun β => (K β).Y fun o => U o β) fun β =>
      ⟨w518011 ((K β).mean _ (hUc β)), (K β).fix _ (hUc β)⟩
  obtain ⟨w896557, w258315, w455385, -⟩ := w525773 (W := w.A.tow058570) w588347
    (x := fun β => (K β).Y fun o => U' o β) fun β =>
      ⟨w518011 ((K β).mean _ (w346357 β)), (K β).fix _ (w346357 β)⟩
  set w433116 : w.A.M.F := w381257 (Finset.univ.erase α) (fun β => (K β).Y fun o => U o β) with w220781
  have w997093 : w381257 (Finset.univ.erase α) (fun β => (K β).Y fun o => U' o β) = w433116 := by
    refine w660159 fun β hβ => ?_
    have w713276 : β ≠ α := Finset.ne_of_mem_erase hβ
    simp only [w789555 _ β w713276]
  have w088177 : w521195 w433116 := w454543 w209780 hN _ _ hmem
  have w934328 : v050344 Z w433116 := w681315 w209780 _ _ hmem fun β hβ =>
    v050344.mono ((K β).fix _ (hUc β)) (fun o o' h => by
      have := congrFun h ⟨β, Finset.ne_of_mem_erase hβ⟩
      simpa [w508491] using this)
  have w654338 : (w889322.v361912 K).Y U = (J.Y fun o => U o α) ⊞₂ w433116 := by
    show w381257 Finset.univ (fun β => (K β).Y fun o => U o β) = _
    rw [w685635 w209780 α _ hmem, hK]
  have w597860 : (w889322.v361912 K).Y U' = (J.Y fun o => U' o α) ⊞₂ w433116 := by
    show w381257 Finset.univ (fun β => (K β).Y fun o => U' o β) = _
    rw [w685635 w258315 α _ w455385, hK, w997093]
  have hunit : dist (J.Y V ⊞₂ F) (J.Y (fun o => U o α) ⊞₂ F) ≤ 50 * sc.e := by
    refine w920300.v476208.w991921 w J J (w856897 := 1) le_rfl (fun P _ => Nat.coprime_one_left _)
      w656899 hcard (hUc α) ?_ κ hV ?_
    · exact (w496256.mono (fun _ _ h => by rw [h]) (fun o o' h => by simp only [h])).symm.symm
    · simpa using w069565
  have w965006 : dist (J.Y fun o => U' o α) (J.Y V) ≤ 20 * sc.e + 20 * w176568 (2 * p + 2 * sc.τ) sc.T :=
    w178017.w514595.w979577 w J J (w346357 α) hV hp w120650
  have hA := (w408906 (W := w.A.tow058570) w517611 w088177 w934328 w073787 w190356).2
  have hB := (w408906 (W := w.A.tow058570) w517611 w088177 w934328 w014727 w190356).2
  have hC := (w408906 (W := w.A.tow058570) w517611 w088177 w934328 (w181844.w005887 w014727 w190356)
    (w181844.w005887 w073787 w190356)).1
  rw [w654338, w597860]
  calc dist ((J.Y fun o => U o α) ⊞₂ w433116 ⊞₂ F) ((J.Y fun o => U' o α) ⊞₂ w433116 ⊞₂ F)
      ≤ dist ((J.Y fun o => U o α) ⊞₂ w433116 ⊞₂ F) (J.Y V ⊞₂ w433116 ⊞₂ F) +
        dist (J.Y V ⊞₂ w433116 ⊞₂ F) ((J.Y fun o => U' o α) ⊞₂ w433116 ⊞₂ F) := dist_triangle _ _ _
    _ ≤ 50 * sc.e + (20 * sc.e + 20 * w176568 (2 * p + 2 * sc.τ) sc.T) := by
      gcongr
      · rw [w661912 (J.Y fun o => U o α), w661912 (J.Y V), ← hA, ← hB, dist_comm, hC]
        exact hunit
      · refine (w933315 _ _ _ _).trans ?_
        rw [dist_self, add_zero]
        refine (w933315 _ _ _ _).trans ?_
        rw [dist_self, add_zero, dist_comm]
        exact w965006

end Step

section w737053

variable {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ] {q' : σ → ℕ} [∀ α, NeZero (q' α)]
  {Γ₀ Γ Θ w223361 : Type} [Fintype Γ₀] [Fintype Γ] [Fintype Θ]

def w332587 (f : Γ₀ → ∀ α, ZMod (q' α)) (act : Γ₀ → Γ → Γ₀) (S : Finset σ) (a : Γ₀) (x : Γ) :
    ∀ α, ZMod (q' α) :=
  fun α => if α ∈ S then f (act a x) α else f a α

theorem w790187 (f : Γ₀ → ∀ α, ZMod (q' α)) (w766263 : v527728 f) (w363119 : Fintype.card Γ₀ = Fintype.card (∀ α, ZMod (q' α)))
    (act : Γ₀ → Γ → Γ₀) (hact : ∀ x, Function.Bijective fun a => act a x)
    (L : Finset σ) (K : ∀ α, w889322 w (ZMod (q' α))) (hK0 : ∀ α ∉ L, K α = v477383.v665726)
    (a : σ → ℕ → ℝ → ℝ≥0) (J : ∀ α, w.w514595 sc (q' α) (a α)) (w439717 : ∀ α ∈ L, (K α).Y = (J α).Y)
    (g : Γ → w223361) (c : Γ → Θ) (w783857 : ∀ x x', g x = g x' ↔ c x = c x')
    (hcard : (Fintype.card Θ : ℝ) ≤ Real.exp sc.T) (κ : σ → Θ → ℤ) {p : ℝ} (hp : p ≤ 1 / 4)
    (hinj : ∀ (S : Finset σ) x, Function.Injective fun a => w332587 f act S a x)
    (w120650 : ∀ (A : w131897 → Γ₀) (X : w131897 → Γ), w369767 (v908891 A X) → ∀ α ∈ L,
      v780494 (fun o => w136914 (fun o => f (act (A o) (X o)) α) o ≠
        w136914 (fun o => f (A o) α + ((κ α (c (X o)) : ℤ) : ZMod (q' α))) o) ≤ p)
    (w069565 : ∀ (A : w131897 → Γ₀) (X : w131897 → Γ), w369767 (v908891 A X) → ∀ α ∈ L,
      v780494 (fun o => w136914 (fun o => f (A o) α + ((κ α (c (X o)) : ℤ) : ZMod (q' α))) o ≠
        κ α (c (X o)) + w136914 (fun o => f (A o) α) o) ≤ sc.τ / 4) :
    Le act (v477383.v663963 f w766263 (w889322.v361912 K)) (w223211 1 g)
      (L.card * (50 * sc.e + (20 * sc.e + 20 * w176568 (2 * p + 2 * sc.τ) sc.T))) := by
  classical
  refine ⟨hact, fun A X w611673 => ?_⟩
  set δ₁ : ℝ := 50 * sc.e + (20 * sc.e + 20 * w176568 (2 * p + 2 * sc.τ) sc.T) with hδ₁
  have w839783 : w851296 w.A.tow058570 (fun o => g (X o)) = w851296 w.A.tow058570 (fun o => c (X o)) :=
    w715882 (fun o o' h => (w783857 _ _).2 h) (fun o o' h => (w783857 _ _).1 h)
  have w395747 : (w223211 (w := w) 1 g).Y X = w851296 w.A.tow058570 (fun o => c (X o)) := by
    rw [w885705, one_smul, w839783]
  have w921668 : ∀ S : Finset σ, w369767 (v908891 (fun o => w332587 f act S (A o) (X o)) X) := by
    intro S
    have hi : Function.Injective fun p : Γ₀ × Γ => (w332587 f act S p.1 p.2, p.2) := by
      rintro ⟨a₁, x₁⟩ ⟨a₂, x₂⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      exact Prod.ext (hinj S x₁ h1) rfl
    have hb : Function.Bijective fun p : Γ₀ × Γ => (w332587 f act S p.1 p.2, p.2) := by
      refine (Fintype.bijective_iff_injective_and_card _).2 ⟨hi, ?_⟩
      simp only [Fintype.card_prod, w363119]
    exact w369767.comp w611673 (w546029 (Equiv.ofBijective _ hb))
  have w424931 : ∀ S ⊆ L, dist ((w889322.v361912 K).Y (fun o => w332587 f act ∅ (A o) (X o)) ⊞₂
      w851296 w.A.tow058570 (fun o => c (X o)))
      ((w889322.v361912 K).Y (fun o => w332587 f act S (A o) (X o)) ⊞₂ w851296 w.A.tow058570 (fun o => c (X o))) ≤
      S.card * δ₁ := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert α S hα ih =>
      intro w862524
      have w150875 : α ∈ L := w862524 (Finset.mem_insert_self α S)
      have h1 := ih (fun β hβ => w862524 (Finset.mem_insert_of_mem hβ))
      have h2 := w313369 (sc := sc) K α (J α) (w439717 α w150875) c hcard (κ α) (w921668 S) (w921668 (insert α S))
        (fun o β hβ => by simp [w332587, Finset.mem_insert, hβ]) hp
        (by
          have := w120650 A X w611673 α w150875
          simpa [w332587, hα] using this)
        (by
          have := w069565 A X w611673 α w150875
          simpa [w332587, hα] using this)
      rw [Finset.card_insert_of_notMem hα, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact (dist_triangle _ _ _).trans (add_le_add h1 h2)
  have h0 : (fun o => w332587 f act ∅ (A o) (X o)) = fun o => f (A o) := by
    funext o α; simp [w332587]
  have hL : (w889322.v361912 K).Y (fun o => w332587 f act L (A o) (X o)) = (w889322.v361912 K).Y (fun o => f (act (A o) (X o))) := by
    show w381257 Finset.univ _ = w381257 Finset.univ _
    refine w660159 fun β _ => ?_
    by_cases hβ : β ∈ L
    · simp only [w332587, hβ, ite_true]
    · rw [hK0 β hβ]; rfl
  have w137697 := w424931 L le_rfl
  rw [h0, hL] at w137697
  show dist ((w889322.v361912 K).Y (fun o => f (A o)) ⊞₂ (w223211 (w := w) 1 g).Y X)
    ((w889322.v361912 K).Y (fun o => f (act (A o) (X o))) ⊞₂ (w223211 (w := w) 1 g).Y X) ≤ _
  rw [w395747]
  exact w137697

end w737053

section w326355

theorem w730214 {𝒦 : Set w.A.M.F} {u v : w.A.M.F} (hu : u ∈ 𝒦) (w573381 : v ∈ 𝒦)
    (h : ∀ z ∈ 𝒦, w530770 z u = w530770 z v) : u = v := by
  have h1 := h u hu
  have h2 := h v w573381
  have hd := v758105 u v
  rw [← w206583, ← w206583] at hd
  have hc : w530770 v u = w530770 u v := w044525 v u
  have : dist u v ^ 2 = 0 := by rw [hd]; linarith
  exact dist_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this)

variable {κ m : ℕ} {q : Fin κ × Fin (m + 1) → ℕ} [∀ α, NeZero (q α)]

def w610803 (K : ∀ α : Fin κ × Fin (m + 1), w889322 w (ZMod (q α))) (i' : ℕ) : w889322 w (∀ α, ZMod (q α)) :=
  w889322.v361912 fun α => if (α.2 : ℕ) ≤ i' then K α else v477383.v665726

theorem w730932 {Γ : Type} [Fintype Γ] {𝒦 : Set w.A.M.F} (w209780 : w062227 𝒦) (t : ℕ → w889322 w Γ)
    (X : w131897 → Γ) (n : ℕ) (hu : ∀ i < n, (t i).Y X ∈ 𝒦) :
    (v113546 t n).Y X = w381257 (Finset.range n) fun i => (t i).Y X := by
  induction n with
  | zero => rw [Finset.range_zero, w715694]; rfl
  | succ n ih =>
    have hmem : ∀ i ∈ insert n (Finset.range n), (t i).Y X ∈ 𝒦 := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_range] at hi
      exact hu i (by omega)
    rw [Finset.range_add_one, w665105 w209780 (by simp) hmem]
    show (v113546 t n).Y X ⊞₂ (t n).Y X = _
    rw [ih (fun i hi => hu i (by omega)), w661912]

theorem w352499 (K : ∀ α : Fin κ × Fin (m + 1), w889322 w (ZMod (q α))) :
    v477383.w623087 (w889322.v361912 fun α => w889322.smul ((m : ℝ≥0) - (α.2 : ℕ)) (K α)) (v113546 (w610803 K) m) 0 := by
  classical
  intro X hX
  obtain ⟨w327966, w598021⟩ := (w834876 (E := fun α o => X o α)).1 hX
  obtain ⟨𝒦, w209780, hmem, -⟩ := w525773 (W := w.A.tow058570) w598021
    (x := fun α => (K α).Y fun o => X o α) fun α =>
      ⟨w518011 ((K α).mean _ (w327966 α)), (K α).fix _ (w327966 α)⟩
  have w800715 : ∀ i' α, (if (α.2 : ℕ) ≤ i' then K α else v477383.v665726).Y (fun o => X o α) =
      if (α.2 : ℕ) ≤ i' then (K α).Y (fun o => X o α) else 0 := by
    intro i' α
    split_ifs <;> rfl
  have w338400 : ∀ i' α, (if (α.2 : ℕ) ≤ i' then (K α).Y (fun o => X o α) else 0) ∈ 𝒦 := by
    intro i' α
    split_ifs
    · exact hmem α
    · exact w209780.zero
  have hpi : ∀ i', (w610803 K i').Y X =
      w381257 Finset.univ fun α => if (α.2 : ℕ) ≤ i' then (K α).Y (fun o => X o α) else 0 := by
    intro i'
    show w381257 Finset.univ (fun α => (if (α.2 : ℕ) ≤ i' then K α else v477383.v665726).Y fun o => X o α) = _
    exact w660159 fun α _ => w800715 i' α
  have w996093 : ∀ i', (w610803 K i').Y X ∈ 𝒦 := fun i' => by
    rw [hpi]; exact w062227.w298875 w209780 fun α _ => w338400 i' α
  rw [w730932 w209780 _ X m fun i _ => w996093 i]
  have hL : (w889322.v361912 fun α => w889322.smul ((m : ℝ≥0) - (α.2 : ℕ)) (K α)).Y X =
      w381257 Finset.univ fun α => ((m : ℝ≥0) - (α.2 : ℕ)) • (K α).Y (fun o => X o α) := rfl
  rw [hL]
  have w169742 : (w381257 Finset.univ fun α => ((m : ℝ≥0) - (α.2 : ℕ)) • (K α).Y (fun o => X o α)) ∈ 𝒦 :=
    w062227.w298875 w209780 fun α _ => w209780.smul _ _ (hmem α)
  have w907243 : (w381257 (Finset.range m) fun i => (w610803 K i).Y X) ∈ 𝒦 :=
    w062227.w298875 w209780 fun i _ => w996093 i
  rw [w730214 w169742 w907243 ?_, dist_self]
  intro z hz
  rw [w368836.w862793 w209780 hz (fun α _ => w209780.smul _ _ (hmem α)),
    w368836.w862793 w209780 hz (fun i _ => w996093 i)]
  simp_rw [hpi, w368836.w862793 w209780 hz (fun α _ => w338400 _ α), w659468]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  have w810971 : ∑ i ∈ Finset.range m, w530770 z (if (α.2 : ℕ) ≤ i then (K α).Y (fun o => X o α) else 0) =
      ((Finset.range m).filter fun i => (α.2 : ℕ) ≤ i).card * w530770 z ((K α).Y fun o => X o α) := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [w810971]
  have w107372 : (Finset.range m).filter (fun i => (α.2 : ℕ) ≤ i) = Finset.Ico (α.2 : ℕ) m := by
    ext i; simp [Finset.mem_Ico]; omega
  rw [w107372, Nat.card_Ico]
  have hle : (α.2 : ℕ) ≤ m := Nat.lt_succ_iff.1 α.2.2
  congr 1
  rw [NNReal.coe_sub (by exact_mod_cast hle)]
  push_cast [hle]
  ring

end w326355

end w920300.w098394
