import P.M63426

set_option autoImplicit false
noncomputable section
namespace w419881.w688233
open MvPolynomial
class w707904 (T : Type) where
  cd : T → ℕ
  inj : Function.Injective cd
open w707904
instance : w707904 Unit := ⟨fun _ => 0, fun _ _ _ => rfl⟩
instance : w707904 ℕ := ⟨id, fun _ _ h => h⟩
instance : w707904 ℤ := ⟨Encodable.encode, Encodable.encode_injective⟩
instance (n : ℕ) : w707904 (Fin n) := ⟨Fin.val, Fin.val_injective⟩
instance (T : Type) [w707904 T] : w707904 (Option T) := ⟨fun o => Encodable.encode (o.map cd), Encodable.encode_injective.comp (Option.map_injective inj)⟩
instance (S T : Type) [w707904 S] [w707904 T] : w707904 (S × T) := ⟨fun p => Encodable.encode (p.map cd cd), Encodable.encode_injective.comp (inj.prodMap inj)⟩
instance (S T : Type) [w707904 S] [w707904 T] : w707904 (S ⊕ T) := ⟨fun p => Encodable.encode (p.map cd cd), Encodable.encode_injective.comp (inj.sumMap inj)⟩
instance (n : ℕ) (T : Type) [w707904 T] : w707904 (Fin n → T) := ⟨fun x => Encodable.encode (List.ofFn (cd ∘ x)), fun _ _ h => inj.comp_left (List.ofFn_injective (Encodable.encode_injective h))⟩
def w392675 (t u : ℕ → ℂ) (n : ℕ) : ℂ := if n % 2 = 0 then t (n / 2) else u (n / 2)
structure v052512 where
  G : (ℕ → (ℕ → ℂ) → Prop) → Prop
  add : G fun _ t => t 0 = t 1 + t 2
  mul : G fun _ t => t 0 = t 1 * t 2
  nat : ∀ p, PrimrecPred p → G fun k _ => p k
  not : ∀ P, G P → G fun k t => ¬ P k t
  and : ∀ P Q, G P → G Q → G fun k t => P k t ∧ Q k t
  w876644 : ∀ P (g : ℕ → ℕ) (v : ℕ → ℕ → ℕ), G P → Primrec g → Primrec₂ v → G fun k t => P (g k) (t ∘ v k)
  w375114 : ∀ P (b : ℕ → ℕ), G P → Primrec b → G fun k t => ∀ n < b k, P (k.pair n) t
  all : ∀ P (b : ℕ → ℕ), G P → Primrec b → G fun k t => ∀ u : ℕ → ℂ, (∀ n, b k ≤ n → u n = 0) → P k (w392675 t u)
  search : ∀ P, G P → (∀ k t, ∃ N, P (Nat.pair k N) t) → ∃ g : ℕ → ℕ, Computable g ∧ ∀ k t, ∃ N ≤ g k, P (Nat.pair k N) t
def w938007 : Prop := Nonempty v052512
def w322740 : Prop := w419881.w960448 → w938007
structure w632472 where
  L : v052512
  α : Type
  enc : α → ℕ
  arr : α → ℕ → ℂ
abbrev top (L : v052512) : w632472 := ⟨L, ℕ × (ℕ → ℂ), Prod.fst, Prod.snd⟩
section
variable (Γ : w632472) (ι : Γ.α → Type) [∀ a, w707904 (ι a)]
abbrev w632472.w899098 : w632472 := ⟨Γ.L, Σ a, ι a, fun z => (Γ.enc z.1).pair (cd z.2), fun z => Γ.arr z.1⟩
abbrev w632472.w427383 : w632472 := ⟨Γ.L, Σ a, ι a → ℂ, fun z => Γ.enc z.1, fun z => w392675 (Γ.arr z.1) (Function.extend cd z.2 0)⟩
def w418122 (P : Γ.α → Prop) : Prop := ∃ P', Γ.L.G P' ∧ ∀ a, P a ↔ P' (Γ.enc a) (Γ.arr a)
def w193074 (F : Γ.α → ℂ) : Prop := w418122 (Γ.w427383 fun _ => Unit) fun z => z.2 () = F z.1
def w568236 : Prop := ∃ (b : ℕ → ℕ) (m : ℕ → ℕ → Prop), Primrec b ∧ PrimrecRel m ∧ ∀ a, (∀ i : ι a, cd i < b (Γ.enc a)) ∧ ∀ n, m (Γ.enc a) n ↔ ∃ i : ι a, cd i = n
variable {ι}
def w063846 (v : ∀ a, ι a) : Prop := ∃ g : ℕ → ℕ, Primrec g ∧ ∀ a, cd (v a) = g (Γ.enc a)
abbrev w417231 (v : Γ.α → ℕ) : Prop := w063846 Γ v
def w682678 (p : Γ.α → Prop) : Prop := ∃ q : ℕ → Prop, PrimrecPred q ∧ ∀ a, p a ↔ q (Γ.enc a)
abbrev w295602 (x : ∀ a, ι a → ℂ) : Prop := w193074 (Γ.w899098 ι) fun z => x z.1 z.2
abbrev v568754 (S : ∀ a, Set (ι a → ℂ)) : Prop := w418122 (Γ.w427383 ι) fun z => z.2 ∈ S z.1
def w309431 (P : ∀ a, MvPolynomial (ι a) ℂ) : Prop := (∃ N, w417231 Γ N ∧ ∀ a, (P a).totalDegree ≤ N a) ∧ w193074 (Γ.w427383 ι) fun z => eval z.2 (P z.1)
def v838904 (Δ : w632472) (σ : Δ.α → Γ.α) : Prop := Δ.L = Γ.L ∧ w417231 Δ (Γ.enc ∘ σ) ∧ ∃ v, Primrec₂ v ∧ ∀ b, Γ.arr (σ b) = Δ.arr b ∘ v (Δ.enc b)
end
def v752736 {ι : Type} [Fintype ι] {N : ℕ} (c : (Fin N → Option ι) → ℂ) : MvPolynomial ι ℂ := ∑ w, C (c w) * ∏ j, (w j).elim 1 X
def w833574 {ι : Type} [w707904 ι] (A : ℕ) (i : ι) : ℤ := (Denumerable.ofNat (List ℤ) A).getD (cd i) 0
def w445742 (Φ : ∀ (Γ : w632472) (ι : Γ.α → Type) [∀ a, w707904 (ι a)], Prop) : Prop := ∀ (Γ : w632472) (ι : Γ.α → Type) [∀ a, w707904 (ι a)], Φ Γ ι
def w817750 (Φ : ∀ (Γ : w632472) (ι : Γ.α → Type) [∀ a, w707904 (ι a)] [∀ a, Fintype (ι a)], Prop) : Prop :=
  ∀ (Γ : w632472) (ι : Γ.α → Type) [∀ a, w707904 (ι a)] [∀ a, Fintype (ι a)], w568236 Γ ι → Φ Γ ι

def w596725 : Prop := w445742 fun Γ ι => v838904 Γ Γ id ∧ v838904 Γ (Γ.w899098 ι) Sigma.fst ∧ v838904 Γ (Γ.w427383 ι) Sigma.fst ∧ (w063846 (Γ.w899098 ι) fun z => z.2) ∧ (w295602 (Γ.w427383 ι) fun z => z.2) ∧
  ∀ Δ σ, v838904 Γ Δ σ → (∀ Θ τ, v838904 Δ Θ τ → v838904 Γ Θ (σ ∘ τ)) ∧ (∀ v : ∀ b, ι (σ b), w063846 Δ v → v838904 (Γ.w899098 ι) Δ fun b => ⟨σ b, v b⟩) ∧
    (v838904 (Γ.w427383 ι) (Δ.w427383 fun b => ι (σ b)) fun z => ⟨σ z.1, z.2⟩) ∧ (∀ P, w418122 Γ P → w418122 Δ fun b => P (σ b)) ∧ (∀ F, w193074 Γ F → w193074 Δ fun b => F (σ b)) ∧ (∀ p, w682678 Γ p → w682678 Δ fun b => p (σ b)) ∧
    (w568236 Γ ι → w568236 Δ fun b => ι (σ b)) ∧ (∀ v : ∀ a, ι a, w063846 Γ v → w063846 Δ fun b => v (σ b)) ∧ ∀ P : ∀ a, MvPolynomial (ι a) ℂ, w309431 Γ P → w309431 Δ fun b => P (σ b)
def w109268 : Prop := (∀ Γ P Q, w418122 Γ P → (w418122 Γ fun a => ¬ P a) ∧ (w418122 Γ Q → w418122 Γ fun a => P a ∧ Q a)) ∧ (∀ Γ p, w682678 Γ p → w418122 Γ p) ∧ w817750 fun Γ ι =>
  (∀ P : ∀ a, ι a → Prop, (w418122 (Γ.w899098 ι) fun z => P z.1 z.2) → w418122 Γ fun a => ∀ i, P a i) ∧ ∀ P : ∀ a, (ι a → ℂ) → Prop, (w418122 (Γ.w427383 ι) fun z => P z.1 z.2) →
    (w418122 Γ fun a => ∀ x, P a x) ∧ ∀ x, w295602 Γ x → w418122 Γ fun a => P a (x a)
def w512857 : Prop := w445742 fun Γ ι => ∀ (κ : Γ.α → Type) [∀ a, w707904 (κ a)] (n : Γ.α → ℕ), w568236 Γ (fun _ => Unit) ∧ (w417231 Γ n → w568236 Γ fun a => Fin (n a)) ∧
  (w568236 Γ ι → (w568236 Γ fun a => Option (ι a)) ∧ (w417231 Γ n → w568236 Γ fun a => Fin (n a) → ι a) ∧ (w568236 Γ κ → (w568236 Γ fun a => ι a × κ a) ∧ w568236 Γ fun a => ι a ⊕ κ a)) ∧
  (∀ v : ∀ a, Fin (n a), w063846 Γ v ↔ w417231 Γ fun a => (v a).1) ∧ (∀ v : ∀ a, ι a × κ a, w063846 Γ v ↔ (w063846 Γ fun a => (v a).1) ∧ w063846 Γ fun a => (v a).2) ∧
  (∀ (w : ∀ a, Fin (n a) → ι a) i, w063846 Γ w → w063846 Γ i → w063846 Γ fun a => w a (i a)) ∧ (∀ v : ∀ a, ι a, w063846 Γ v → (w063846 Γ fun a => some (v a)) ∧ (w063846 Γ fun a => (.inl (v a) : ι a ⊕ κ a)) ∧ (w063846 Γ fun a => (.inr (v a) : κ a ⊕ ι a)) ∧ (∀ v', w063846 Γ v' → w682678 Γ fun a => v a = v' a) ∧
    ∀ A, w417231 Γ A → w063846 Γ fun a => w833574 (A a) (v a)) ∧ w063846 Γ fun a => (none : Option (ι a))
def w181703 : Prop := (∀ (Γ : w632472) u v, w417231 Γ u → w417231 Γ v → (∀ g : ℕ → ℕ → ℕ, Primrec₂ g → w417231 Γ fun a => g (u a) (v a)) ∧ (w417231 Γ fun a => u a ^ v a) ∧ (w063846 Γ fun a => (u a : ℤ)) ∧
    ∀ p, PrimrecRel p → w682678 Γ fun a => p (u a) (v a)) ∧ (∀ (Γ : w632472) (z : Γ.α → ℤ), w063846 Γ z → w417231 Γ fun a => (z a).natAbs) ∧
  (∀ Γ p q, w682678 Γ p → (w682678 Γ fun a => ¬ p a) ∧ (w682678 Γ q → w682678 Γ fun a => p a ∧ q a) ∧ ∀ [DecidablePred p], w417231 Γ fun a => if p a then 1 else 0) ∧ (∀ Γ, w417231 Γ Γ.enc) ∧ w817750 fun Γ ι =>
    (∀ g : ∀ a, ι a → ℕ, (w417231 (Γ.w899098 ι) fun z => g z.1 z.2) → w417231 Γ fun a => ∑ i, g a i) ∧ ∀ p : ∀ a, ι a → Prop, (w682678 (Γ.w899098 ι) fun z => p z.1 z.2) → w682678 Γ fun a => ∀ i, p a i
def w662175 : Prop := (∀ Γ F G, w193074 Γ F → w193074 Γ G → (w418122 Γ fun a => F a = G a) ∧ (w193074 Γ fun a => F a + G a) ∧ (w193074 Γ fun a => F a * G a) ∧ (w193074 Γ fun a => F a - G a) ∧
    (∀ n, w417231 Γ n → w193074 Γ fun a => F a ^ n a) ∧ ∀ p [DecidablePred p], w418122 Γ p → w193074 Γ fun a => if p a then F a else G a) ∧ (∀ (Γ : w632472) (z : Γ.α → ℤ), w063846 Γ z → w193074 Γ fun a => z a) ∧
  (∀ (Γ : w632472) n, w417231 Γ n → w193074 Γ fun a => Γ.arr a (n a)) ∧ w817750 fun Γ ι => ∀ x : ∀ a, ι a → ℂ, w295602 Γ x → (w193074 Γ fun a => ∑ i, x a i) ∧ (w193074 Γ fun a => ∏ i, x a i) ∧ (w295602 Γ fun a (o : Option (ι a)) => o.elim 1 (x a)) ∧
    (∀ (κ : Γ.α → Type) [∀ a, w707904 (κ a)] (y : ∀ a, κ a → ℂ), w295602 Γ y → w295602 Γ fun a => Sum.elim (x a) (y a)) ∧
    (∀ F : ∀ a, (ι a → ℂ) → ℂ, (w193074 (Γ.w427383 ι) fun z => F z.1 z.2) → w193074 Γ fun a => F a (x a)) ∧
      ∀ (φ : ∀ a, (ι a → ℂ) → ι a → ℂ) n, (w295602 (Γ.w427383 ι) fun z => φ z.1 z.2) → w417231 Γ n → w295602 Γ fun a => (φ a)^[n a] (x a)
def w028297 : Prop := w817750 fun Γ ι => ∀ N, w417231 Γ N → (∀ P : Γ.α → ℕ → Prop, (w418122 (Γ.w899098 fun _ => ℕ) fun z => P z.1 z.2) → w418122 Γ fun a => ∃ n ≤ N a, P a n) ∧
  ∀ P : ∀ a, (ι a → ℤ) → Prop, (w418122 (Γ.w899098 fun _ => ℕ) fun z => P z.1 (w833574 z.2)) → w418122 Γ fun a => ∃ c : ι a → ℤ, (∀ i, (c i).natAbs ≤ N a) ∧ P a c
def w316072 : Prop := w817750 fun Γ ι => (∀ N, w417231 Γ N → (∀ a (R : MvPolynomial (ι a) ℂ), R.totalDegree ≤ N a ↔ ∃ c : (Fin (N a) → _) → ℂ, R = v752736 c) ∧
    (∀ c : ∀ a, (Fin (N a) → Option (ι a)) → ℂ, w295602 Γ c → w309431 Γ fun a => v752736 (c a)) ∧ ∀ a (T : Set (MvPolynomial (ι a) ℂ)), (∀ A ∈ T, A.totalDegree ≤ N a) →
      ∃ c : (Fin (N a) → Option (ι a)) × (Fin (N a) → Option (ι a)) → ℂ, ∀ x, (∀ A ∈ T, eval x A = 0) ↔ ∀ w, eval x (v752736 fun w' => c (w, w')) = 0) ∧
  ∀ P : ∀ a, MvPolynomial (ι a) ℂ, w309431 Γ P → (∀ i, w063846 Γ i → w309431 Γ fun a => pderiv (i a) (P a)) ∧ (v568754 Γ fun a => {u : Unit → ℂ | ∃ m, (P a).coeff m = u ()}) ∧ w418122 Γ fun a => Irreducible (P a)
def w807413 : Prop := ∀ (L : v052512) (P : ℕ × (ℕ → ℂ) → ℕ → Prop) (b : ℕ → ℕ), Primrec b → (w418122 ((top L).w899098 fun _ => ℕ) fun z => P z.1 z.2) → (∀ a, Monotone (P a) ∧ ∃ N, P a N) →
  ∃ G : ℕ → ℕ, Computable G ∧ ∀ k a, a.1 ≤ b k → P a (G k)

structure w032377 : Prop where
  mor : w596725
  w710044 : w109268
  w698839 : w512857
  num : w181703
  w780666 : w662175
  bdd : w028297
  w455305 : w316072

end w419881.w688233
