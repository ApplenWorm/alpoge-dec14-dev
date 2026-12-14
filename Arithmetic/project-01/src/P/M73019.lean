import P.M11493
import P.M90557
set_option autoImplicit false
noncomputable section
namespace w419881.w173268
open MvPolynomial w848704 w957154.A w419881.w688233 w419881.v801397
def w682469 (Γ : w632472) {ι κ : Γ.α → Type} [∀ a, w707904 (ι a)] [∀ a, w707904 (κ a)] (π : ∀ a, κ a → v921748 (ι a)) : Prop := w309431 (Γ.w899098 κ) fun z => π z.1 z.2
section
variable (K : w032377) {Γ Δ : w632472} {ι κ : Γ.α → Type} [∀ a, w707904 (ι a)] [∀ a, w707904 (κ a)] {F : Γ.α → ℂ} {n r : Γ.α → ℕ}
  {x : ∀ a, ι a → ℂ} {A : ∀ a, v921748 (ι a)} {π : ∀ a, κ a → v921748 (ι a)} {S U : ∀ a, Set (ι a → ℂ)}
include K

theorem w329202 {σ : Δ.α → Γ.α} (m : v838904 Γ Δ σ) (h : w682469 Γ π) : w682469 Δ fun b => π (σ b) :=
  have h : w309431 (Γ.w899098 κ) fun z => π z.1 z.2 := h
  (w351627.w462872 K (((K.mor Γ κ).2.2.2.2.2 _ _ (w351627.w871141 K m (w351627.v653153 K Δ fun b => κ (σ b)))).2.1 _ (w351627.v933449 K Δ fun b => κ (σ b))) h :)
theorem v514491 (Γ : w632472) : w193074 (Γ.w427383 fun _ => Unit) fun z => z.2 () := (w351627.w156992 K (w351627.v098781 K Γ fun _ => Unit) (w351627.w685942 _ ()) :)
theorem w271716 {Φ : Γ.α → ℂ → Prop} (h : w418122 (Γ.w427383 fun _ => Unit) fun z => Φ z.1 (z.2 ())) : w418122 Γ fun a => ∀ c, Φ a c :=
  w351627.v694194 (w351627.w623312 K (w351627.w349486 K Γ) h) fun _ => ⟨fun o _ => o _, fun o c => o fun _ => c⟩
theorem w074761 (h : w193074 Γ F) (h' : w295602 Γ x) : w295602 Γ fun a => F a • x a := (w351627.v665522 K (w351627.w485854 K (w351627.v653153 K Γ ι) h) h' :)
theorem w161593 {p : ∀ a, ι a ⊕ κ a → ℂ} (h : w295602 Γ p) : w295602 Γ fun a => p a ∘ .inl :=
  (w351627.w191004 K (w351627.v653153 K Γ ι) h ((K.w698839 (Γ.w899098 ι) (fun z => ι z.1) (fun z => κ z.1) fun _ => 0).2.2.2.2.2.2.1 _ (w351627.v933449 K Γ ι)).2.1 :)
theorem v958399 {p : ∀ a, ι a ⊕ κ a → ℂ} (h : w295602 Γ p) : w295602 Γ fun a => p a ∘ .inr :=
  (w351627.w191004 K (w351627.v653153 K Γ κ) h ((K.w698839 (Γ.w899098 κ) (fun z => κ z.1) (fun z => ι z.1) fun _ => 0).2.2.2.2.2.2.1 _ (w351627.v933449 K Γ κ)).2.2.1 :)
theorem w597710 (h : w568236 Γ ι) (h' : w568236 Γ κ) : w568236 Γ fun a => ι a ⊕ κ a := (((K.w698839 Γ ι κ fun _ => 0).2.2.1 h).2.2 h').2

variable [∀ a, Fintype (ι a)] (t : w568236 Γ ι)
include t
theorem w219778 {y : ∀ a, κ a → ℂ} (h : w295602 Γ x) (h' : w295602 Γ y) : w295602 Γ fun a => Sum.elim (x a) (y a) := (K.w780666.2.2.2 Γ ι t x h).2.2.2.1 κ y h'
theorem w461819 (h : w295602 Γ x) : w418122 Γ fun a => x a ≠ 0 := w351627.v713283 K (w351627.w253926 K t h (y := fun _ => 0) (w351627.v356603 K _))
theorem w267604 (h : w682469 Γ π) (h' : w295602 Γ x) : w295602 Γ fun a => ev (π a) (x a) :=
  have h : w309431 (Γ.w899098 κ) fun z => π z.1 z.2 := h
  (w351627.w130823 K (w351627.w864074 K (w351627.v653153 K Γ κ) t) h (w351627.w119351 K (w351627.v653153 K Γ κ) h') :)
theorem w733208 (h : w682469 Γ π) : w295602 (Γ.w427383 ι) fun z => ev (π z.1) z.2 :=
  w267604 K (π := fun z : (Γ.w427383 ι).α => π z.1) (w351627.w864074 K (w351627.w454046 K Γ ι) t) (w329202 K (w351627.w454046 K Γ ι) h) (w351627.v098781 K Γ ι)
theorem w579851 (h : w309431 Γ A) : w418122 Γ fun a => A a ≠ 0 :=
  w351627.v713283 K (w351627.v694194 (w351627.w623312 K t (w351627.eq K h.2 (w351627.v356603 K _))) fun a => ⟨fun o y => by rw [o, map_zero], fun o => MvPolynomial.funext fun y => (o y).trans (map_zero _).symm⟩)
variable (E : w362864)
include E
theorem w780557 (hn : w417231 Γ n) (Φ : ∀ a, v921748 (ι a) → Prop) (h : ∀ Δ σ, v838904 Γ Δ σ → ∀ P : ∀ b, v921748 (ι (σ b)), w309431 Δ P → w418122 Δ fun b => Φ (σ b) (P b)) :
    w418122 Γ fun a => ∃ P : v921748 (ι a), P.totalDegree ≤ n a ∧ Φ a P :=
  w351627.v694194 ((E K Γ ι t n hn).2.1 (fun _ => Unit) (fun a P => Φ a (P ())) (w351627.w349486 K Γ) fun Δ σ m P hP => h Δ σ m _
    (w351627.w462872 K (((K.mor Δ fun _ => Unit).2.2.2.2.2 Δ id (K.mor Δ fun _ => Unit).1).2.1 (fun _ => ()) (w351627.w685942 Δ ())) hP :))
    fun _ => ⟨fun ⟨P, a, b⟩ => ⟨fun _ => P, fun _ => a, b⟩, fun ⟨P, a, b⟩ => ⟨P (), a (), b⟩⟩

theorem w835798 (hn : w417231 Γ n) (hr : w417231 Γ r) (hS : v568754 Γ S) : w418122 Γ fun a => w457291 (n a) (r a) (S a) := by
  refine w351627.v694194 (w351627.v713283 K ((E K Γ ι t _ (w351627.w685942 Γ 1)).2.1 (fun a => Fin (r a)) (fun a π => ¬ ∃ A : v921748 (Fin (r a)), A.totalDegree ≤ n a ∧ A ≠ 0 ∧ ∀ x ∈ S a, eval (ev π x) A = 0)
    (w351627.w616670 K hr :) fun Δ σ m π hπ => w351627.v713283 K (w780557 K (w351627.w864074 K m (w351627.w616670 K hr :) :) E (w351627.w184345 K m hn :) (fun b A => A ≠ 0 ∧ ∀ x ∈ S (σ b), eval (ev (π b) x) A = 0) fun Θ τ m' A hA => ?_)))
    fun a => ⟨fun h ⟨π, a, b⟩ => b ((h π a).imp fun _ o => ⟨o.2.1, o.1, o.2.2⟩), fun h π a => by_contra fun b => h ⟨π, a, fun ⟨A, o⟩ => b ⟨A, o.2.1, o.1, o.2.2⟩⟩⟩
  replace hπ : w682469 Δ π := hπ
  have w001921 := w351627.w864074 K m' (w351627.w864074 K m (w351627.w616670 K hr :) :)
  have w990296 := w351627.w864074 K m' (w351627.w864074 K m t :)
  have w := w351627.w454046 K Θ fun c => ι (σ (τ c))
  exact (w351627.w464246 K (w579851 K w001921 hA) (w351627.w623312 K w990296 (w351627.v825352 K (w351627.pS K m' (w351627.pS K m hS :) :) (w351627.eq K (w351627.w130823 K (w351627.w864074 K w w001921 :) (w351627.w462872 K w hA :) (w733208 K w990296 (w329202 K m' hπ :) :) :) (w351627.v356603 K _)))) :)

theorem w151909 (hn : w417231 Γ n) (hr : w417231 Γ r) (hS : v568754 Γ S) : w418122 Γ fun a => w192580 (n a) (r a) (S a) := by
  refine w351627.v694194 ((E K Γ ι t _ (w351627.w685942 Γ 1)).2.1 (fun a => Fin (r a)) (fun a π => ∃ A : v921748 (Fin (r a)), A.totalDegree ≤ n a ∧ A ≠ 0 ∧ ∀ u, eval u A ≠ 0 → ∃ x ∈ S a, ev π x = u)
    (w351627.w616670 K hr :) fun Δ σ m π hπ => w780557 K (w351627.w864074 K m (w351627.w616670 K hr :) :) E (w351627.w184345 K m hn :) (fun b A => A ≠ 0 ∧ ∀ u, eval u A ≠ 0 → ∃ x ∈ S (σ b), ev (π b) x = u) fun Θ τ m' A hA => ?_)
    fun a => ⟨fun ⟨π, B, a, b, c, d⟩ => ⟨π, a, B, c, b, d⟩, fun ⟨π, a, B, c, b, d⟩ => ⟨π, B, a, b, c, d⟩⟩
  replace hπ : w682469 Δ π := hπ
  have w001921 := w351627.w864074 K m' (w351627.w864074 K m (w351627.w616670 K hr :) :)
  have w := w351627.w454046 K Θ fun c => Fin (r (σ (τ c)))
  have w990296 := w351627.w864074 K w (w351627.w864074 K m' (w351627.w864074 K m t :) :)
  have w' := w351627.w454046 K (Θ.w427383 fun c => Fin (r (σ (τ c)))) fun c => ι (σ (τ c.1))
  exact (w351627.w464246 K (w579851 K w001921 hA) (w351627.w623312 K w001921 (w351627.v825352 K (w351627.v713283 K (w351627.eq K hA.2 (w351627.v356603 K _))) (w351627.w604243 K w990296 (w351627.w464246 K (w351627.pS K w (w351627.pS K m' (w351627.pS K m hS :) :) :)
    (w351627.w253926 K (w351627.w864074 K w' (w351627.w864074 K w w001921 :) :) (w733208 K w990296 (w329202 K w (w329202 K m' hπ :) :) :) (w351627.w119351 K w' (w351627.v098781 K Θ fun c => Fin (r (σ (τ c)))) :) :))))) :)

theorem w403806 (hn : w417231 Γ n) (hS : v568754 Γ S) : w418122 Γ fun a => w346320 (n a) (S a) := by
  refine (E K Γ ι t n hn).1 _ fun Δ σ m r hr => (E K Δ _ (w351627.w864074 K m t :) _ (w351627.w184345 K m hn :)).1 (fun b a => w192580 (n (σ b)) (r b) (S (σ b)) ∧ w457291 a (r b + 1) (S (σ b)) ∧
    ∀ A : v921748 (ι (σ b)), A.totalDegree ≤ a → (∀ x ∈ S (σ b), eval x A = 0) ∨ w457291 (n (σ b)) (r b) {x ∈ S (σ b) | eval x A = 0}) fun Θ τ m' a ha => ?_
  have w990296 := w351627.w864074 K m' (w351627.w864074 K m t :)
  have h1 := w351627.w184345 K m' (w351627.w184345 K m hn :)
  have h2 := w351627.w184345 K m' hr
  have h3 := w351627.pS K m' (w351627.pS K m hS :)
  refine w351627.w464246 K (w151909 K w990296 E h1 h2 h3) (w351627.w464246 K (w835798 K w990296 E ha (w351627.w317951 K h2 (w351627.w685942 Θ 1) :) h3) (w351627.v694194 (w351627.v713283 K (w780557 K w990296 E ha
    (fun c A => ¬ ((∀ x ∈ S (σ (τ c)), eval x A = 0) ∨ w457291 (n (σ (τ c))) (r (τ c)) {x ∈ S (σ (τ c)) | eval x A = 0})) fun Ξ ρ m'' A hA => ?_))
    fun _ => ⟨fun h ⟨A, a, b⟩ => b (h A a), fun h A a => by_contra fun b => h ⟨A, a, b⟩⟩))
  have z := w351627.eq K hA.2 (w351627.v356603 K _)
  exact (w351627.v713283 K (w351627.w179868 K (w351627.w623312 K (w351627.w864074 K m'' w990296 :) (w351627.v825352 K (w351627.pS K m'' h3 :) z)) (w835798 K (S := fun c => {x ∈ S (σ (τ (ρ c))) | eval x (A c) = 0}) (w351627.w864074 K m'' w990296 :) E (w351627.w184345 K m'' h1 :) (w351627.w184345 K m'' h2 :)
    (w351627.w464246 K (w351627.pS K m'' h3 :) z :))) :)

theorem v015092 (hn : w417231 Γ n) (hU : v568754 Γ U) (hS : v568754 Γ S) : w418122 Γ fun a => w779472 (n a) (U a) (S a) := by
  refine (E K Γ ι t n hn).2.1 (fun a => Fin (n a)) (fun a A => S a = {x ∈ U a | ∀ i, eval x (A i) = 0}) (w351627.w616670 K hn :) fun Δ σ m A hA => ?_
  replace hA : w682469 Δ A := hA
  have w990296 := w351627.w864074 K m t
  exact w351627.v694194 (w351627.w623312 K w990296 (w351627.w134197 K (w351627.pS K m hS :) (w351627.w464246 K (w351627.pS K m hU :) (w351627.w379053 K (w351627.w864074 K (w351627.w454046 K Δ fun b => ι (σ b)) (w351627.w864074 K m (w351627.w616670 K hn :) :) :) (w351627.eq K (w733208 K w990296 hA :) (w351627.v356603 K _))))) :)
    fun _ => Set.ext_iff
end

theorem w321436 (E : w362864) : w036985 := by
  refine fun K => ⟨fun Γ ι _ _ t n U Z hn hU w512847 => ⟨v015092 K t E hn hU w512847, w403806 K t E hn w512847⟩, fun Γ n N M hn hN hM => ?_⟩
  have w975862 := w351627.w616670 K (w351627.w317951 K hN (w351627.w685942 Γ 1) :)
  have w412504 := w351627.w616670 K (w351627.w317951 K hM (w351627.w685942 Γ 1) :)
  have w014643 := w597710 K w975862 w412504
  have w := w351627.w454046 K Γ fun a => Fin (N a + 1) ⊕ Fin (M a + 1)
  have v := w351627.v098781 K Γ fun a => Fin (N a + 1) ⊕ Fin (M a + 1)
  have pr : v568754 Γ fun a => w140197 ℂ (N a) (M a) := (w351627.w464246 K (w461819 K (w351627.w864074 K w w975862 :) (w161593 K v :)) (w461819 K (w351627.w864074 K w w412504 :) (v958399 K v :)) :)
  refine ⟨fun Z w512847 => ?_, pr, fun Z w512847 => ?_⟩
  · have w := w351627.w454046 K Γ fun a => Fin (N a + 1)
    have v := w351627.v098781 K Γ fun a => Fin (N a + 1)
    have w' := w351627.w454046 K (Γ.w427383 fun a => Fin (N a + 1)) fun _ => Unit
    have u := v514491 K (Γ.w427383 fun a => Fin (N a + 1))
    exact (w351627.w464246 K (v015092 K (U := fun a => ({x | x ≠ 0} : Set (Fin (N a + 1) → ℂ))) w975862 E hn (w461819 K (w351627.w864074 K w w975862 :) v :) w512847) (w351627.w464246 K (w403806 K w975862 E hn w512847) (w351627.w623312 K w975862 (w351627.v825352 K w512847
      (w271716 K (Γ := Γ.w427383 fun a => Fin (N a + 1)) (Φ := fun z c => c ≠ 0 → c • z.2 ∈ Z z.1) (w351627.v825352 K (w351627.v713283 K (w351627.eq K u (w351627.v356603 K _))) (w351627.v509008 K (w351627.w864074 K w' (w351627.w864074 K w w975862 :) :) (w351627.pS K w' (w351627.pS K w w512847 :) :) (w074761 K u (w351627.w119351 K w' v :) :) :) :))))) :)
  · have w' := w351627.w454046 K (Γ.w427383 fun a => Fin (N a + 1) ⊕ Fin (M a + 1)) fun _ => Unit
    have w'' := w351627.w454046 K ((Γ.w427383 fun a => Fin (N a + 1) ⊕ Fin (M a + 1)).w427383 fun _ => Unit) fun _ => Unit
    have u := w351627.w485854 K w'' (v514491 K _)
    have u' := v514491 K ((Γ.w427383 fun a => Fin (N a + 1) ⊕ Fin (M a + 1)).w427383 fun _ => Unit)
    have v' := w351627.w119351 K w'' (w351627.w119351 K w' v :)
    have k := w351627.v825352 K (w351627.v713283 K (w351627.eq K u (w351627.v356603 K _))) (w351627.v825352 K (w351627.v713283 K (w351627.eq K u' (w351627.v356603 K _))) (w351627.v509008 K (w351627.w864074 K w'' (w351627.w864074 K w' (w351627.w864074 K w w014643 :) :) :) (w351627.pS K w'' (w351627.pS K w' (w351627.pS K w w512847 :) :) :)
      (w219778 K (w351627.w864074 K w'' (w351627.w864074 K w' (w351627.w864074 K w w975862 :) :) :) (w074761 K u (w161593 K v' :) :) (w074761 K u' (v958399 K v' :) :) :) :))
    exact (w351627.w464246 K (v015092 K w014643 E hn pr w512847) (w351627.w464246 K (w403806 K w014643 E hn w512847) (w351627.w623312 K w014643 (w351627.v825352 K w512847
      (w271716 K (Γ := Γ.w427383 fun a => Fin (N a + 1) ⊕ Fin (M a + 1)) (Φ := fun z s => ∀ t : ℂ, s ≠ 0 → t ≠ 0 → Sum.elim (s • (z.2 ∘ .inl)) (t • (z.2 ∘ .inr)) ∈ Z z.1)
        (w271716 K (Γ := (Γ.w427383 fun a => Fin (N a + 1) ⊕ Fin (M a + 1)).w427383 fun _ => Unit) (Φ := fun z t => z.2 () ≠ 0 → t ≠ 0 → Sum.elim (z.2 () • (z.1.2 ∘ .inl)) (t • (z.1.2 ∘ .inr)) ∈ Z z.1.1) k))))) :)

end w419881.w173268
