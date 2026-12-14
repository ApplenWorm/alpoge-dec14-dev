import P.M40018
set_option autoImplicit false

noncomputable section
open w419881.w688233
namespace w341306.w618655
namespace w419764
def w580876 (n d N : ℕ) (t : ℕ → ℂ) (i : w529675 n d N) : ℂ := t (w707904.cd i)
def Q (E : ℕ → ℕ) (n d N : ℕ) (t : ℕ → ℂ) (b : ℕ) : Prop := 3 ≤ d → w418408 (w580876 n d N t) → w808923 (E b) b (w596710 (w580876 n d N t)) (w580876 n d N t)
theorem w597550 {Γ : w632472} {k : Γ.α → ℕ} {g : ℕ → ℕ} (hg : Primrec g) (h : w417231 Γ k) : w417231 Γ fun a => g (k a) := h.elim fun f h => ⟨fun e => g (f e), hg.comp h.1, fun a => congrArg g (h.2 a)⟩
theorem pm {a b a' b' : ℕ} (h : a ≤ a') (k : b ≤ b') : a.pair b ≤ a'.pair b' :=
  (h.eq_or_lt.elim (fun e => (congrArg (Nat.pair · b) e).le) fun l => (Nat.pair_lt_pair_left b l).le).trans (k.eq_or_lt.elim (fun e => (congrArg a'.pair e).le) fun l => (Nat.pair_lt_pair_right a' l).le)
theorem w590779 (K : w032377) (m : w803312) (w086941 : w876129) (w511031 : w608951) {E : ℕ → ℕ} (hE : Primrec E) (Γ : w632472) {n d N b : Γ.α → ℕ} (hn : w417231 Γ n) (hd : w417231 Γ d) (hN : w417231 Γ N) (hb : w417231 Γ b) :
    w418122 Γ fun a => Q E (n a) (d a) (N a) (Γ.arr a) (b a) := by
  have i := (K.mor Γ fun a => w529675 (n a) (d a) (N a)).2.2.2.1
  have v := K.w780666.2.2.1 (Γ.w899098 fun a => w529675 (n a) (d a) (N a)) (fun z => w707904.cd z.2) i
  obtain ⟨t, p, u⟩ := w086941 Γ n d N (fun a => w580876 (n a) (d a) (N a) (Γ.arr a)) hn hd hN v
  have f := w511031 Γ (fun a => w529675 (n a) (d a) (N a)) t (fun a => E (b a)) b n (fun a => w580876 (n a) (d a) (N a) (Γ.arr a)) _ (w597550 hE hb) hb hn v p
  have l := K.w710044.2.1 Γ _ ((K.num.1 Γ (fun _ => 3) d (w597550 (Primrec.const 3) hd) hd).2.2.2 _ Primrec.nat_le)
  exact (m.1 Γ _ _ l (m.1 Γ _ _ u f).2).2
end w419764
open w419764 in
theorem w486187 : w938007 → w032377 → w807413 → w803312 → w876129 → w608951 → v875870 → v587365 := by
  rintro ⟨L⟩ K s m w086941 w511031 co E hE
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have w780697 : Primrec fun e : ℕ => e.unpair.2 := Primrec.snd.comp Primrec.unpair
  have k : w417231 (((top L).w899098 fun _ => ℕ).w899098 fun _ => ℕ) fun w => w.1.1.1 := ⟨fun e => e.unpair.1.unpair.1, u1.comp u1, fun w => by simp only [Nat.unpair_pair]; rfl⟩
  have f := w590779 K m w086941 w511031 hE _ (w597550 u1 k) (w597550 u1 (w597550 w780697 k)) (w597550 w780697 (w597550 w780697 k)) (K.mor ((top L).w899098 fun _ => ℕ) fun _ => ℕ).2.2.2.1
  have g := (K.bdd ((top L).w899098 fun _ => ℕ) (fun _ => Unit) (K.w698839 _ (fun _ => Unit) (fun _ => Unit) 0).1 (fun z => z.2) (K.mor (top L) fun _ => ℕ).2.2.2.1).1
    (fun z b => Q E z.1.1.unpair.1 z.1.1.unpair.2.unpair.1 z.1.1.unpair.2.unpair.2 z.1.2 b) f
  obtain ⟨G, c, h⟩ := s L (fun a M => ∃ b ≤ M, Q E a.1.unpair.1 a.1.unpair.2.unpair.1 a.1.unpair.2.unpair.2 a.2 b) (fun k => k.pair (k.pair k))
    (Primrec₂.natPair.comp Primrec.id (Primrec₂.natPair.comp Primrec.id Primrec.id)) g fun a => ⟨fun _ _ l ⟨b, x, y⟩ => ⟨b, x.trans l, y⟩, by
      by_contra z
      exact z ⟨0, 0, le_rfl, fun d3 nu => (z ((co _ _ _ _ d3 nu).exists.imp fun b q => ⟨b, le_rfl, fun _ _ => q _⟩)).elim⟩⟩
  refine ⟨G, c, fun σ n l1 d w079641 N w166225 y d3 nu => ?_⟩
  obtain ⟨b, l, q⟩ := h σ (n.pair (d.pair N), Function.extend w707904.cd y 0) (pm l1 (pm w079641 w166225))
  simp only [Nat.unpair_pair] at q
  rw [Q, show w580876 n d N (Function.extend w707904.cd y 0) = y from funext fun i => w707904.inj.extend_apply y 0 i] at q
  exact ⟨b, l, q d3 nu⟩
end w341306.w618655
