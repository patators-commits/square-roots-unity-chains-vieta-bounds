module

public import SquareRootsUnityChains.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

set_option maxHeartbeats 1200000

namespace SquareRootsUnityChains

def M (n : ℕ) : Finset ℕ :=
  (A n).filter fun a => 1 < a ∧ a + 1 < n

def Q (k a n : ℕ) : Prop :=
  a ^ 2 + n ^ 2 = k * a * n + 1

def predecessor (p : ℕ × ℕ) : ℕ :=
  X p.1 (p.2 - 1)

theorem mem_A {a n : ℕ} :
    a ∈ A n ↔
      a < n ∧ 0 < a ∧ n ∣ a ^ 2 - 1 ∧ a ∣ n ^ 2 - 1 := by
  simp only [A, Finset.mem_filter, Finset.mem_Ioo]
  exact ⟨fun ⟨⟨h0, hn⟩, hd⟩ => ⟨hn, h0, hd⟩, fun ⟨hn, h0, hd⟩ => ⟨⟨h0, hn⟩, hd⟩⟩

theorem mem_M {a n : ℕ} :
    a ∈ M n ↔ a ∈ A n ∧ 1 < a ∧ a + 1 < n := by
  simp only [M, Finset.mem_filter]

theorem X_zero (k : ℕ) : X k 0 = 0 := by
  simp [X]

theorem X_one (k : ℕ) : X k 1 = 1 := by
  simp [X]

theorem X_two (k : ℕ) : X k 2 = k := by
  simp [X]

theorem X_rec (k i : ℕ) :
    X k (i + 2) = k * X k (i + 1) - X k i := by
  simp only [X]


theorem sq_as_mul (a : ℕ) :
    a ^ 2 = a * a := by
  change (1 * a) * a = a * a
  rw [Nat.one_mul]

theorem shift_sq (a d : ℕ) :
    a * a + (a + d) * (a + d) =
      2 * (a * (a + d)) + d * d := by
  rw [Nat.add_mul a d (a + d),
      Nat.mul_add a a d,
      Nat.mul_add d a d,
      Nat.mul_comm d a]
  omega


theorem X_rise {k : ℕ} (hk : 3 ≤ k) (i : ℕ) :
    X k i < X k (i + 1) := by
  induction i with
  | zero =>
      simp [X]
  | succ i ih =>
      change X k (i + 1) < X k (i + 2)
      have h := Nat.mul_le_mul_right (X k (i + 1)) hk
      rw [X_rec k i]
      omega

theorem X_step {k : ℕ} (hk : 3 ≤ k) (i : ℕ) :
    X k (i + 2) + X k i = k * X k (i + 1) := by
  have h := X_rise hk i
  have h' := Nat.mul_le_mul_right (X k (i + 1)) hk
  rw [X_rec k i]
  exact Nat.sub_add_cancel (by omega)

theorem X_index_lt {k i j : ℕ}
    (hk : 3 ≤ k) (hij : i < j) :
    X k i < X k j := by
  induction j with
  | zero =>
      omega
  | succ j ih =>
      by_cases e : i = j
      · subst i
        exact X_rise hk j
      · exact Nat.lt_trans (ih (by omega)) (X_rise hk j)

theorem X_index_bound {k : ℕ} (hk : 3 ≤ k) (i : ℕ) :
    i ≤ X k i := by
  induction i with
  | zero =>
      exact Nat.zero_le _
  | succ i ih =>
      have h := X_rise hk i
      omega

theorem X_gap {k r : ℕ} (hk : 3 ≤ k) (hr : 3 ≤ r) :
    1 < X k (r - 1) ∧ 2 * X k (r - 1) < X k r := by
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, r = i + 3 :=
    ⟨r - 3, by omega⟩
  rw [show i + 3 - 1 = i + 2 by omega]
  have h₁ := X_index_bound hk (i + 2)
  have h₂ := X_rise hk (i + 1)
  have h₃ := X_step hk (i + 1)
  have h₄ := Nat.mul_le_mul_right (X k (i + 2)) hk
  change X k (i + 3) + X k (i + 1) =
    k * X k (i + 2) at h₃
  change X k (i + 1) < X k (i + 2) at h₂
  omega


theorem growth_aux {k l a b : ℕ}
    (hk : 3 ≤ k) (hkl : k < l) (hab : a < b) :
    k * a + 2 * b ≤ l * b + 2 * a := by
  obtain ⟨d, hd⟩ :=
    Nat.exists_eq_add_of_le (Nat.le_of_lt hab)
  have hb : b = a + d := by omega
  have h₁ := Nat.mul_le_mul_right d hk
  have h₂ :=
    Nat.mul_le_mul_right (a + d) (Nat.le_of_lt hkl)
  rw [Nat.mul_add k a d] at h₂
  rw [hb]
  omega

theorem X_base_growth {k l : ℕ}
    (hk : 3 ≤ k) (hkl : k < l) (i : ℕ) :
    X k (i + 1) ≤ X l (i + 1) ∧
    X k (i + 2) + X l (i + 1) <
      X l (i + 2) + X k (i + 1) := by
  induction i with
  | zero =>
      change X k 1 ≤ X l 1 ∧
        X k 2 + X l 1 < X l 2 + X k 1
      rw [X_one k, X_one l, X_two k, X_two l]
      exact ⟨Nat.le_refl _, Nat.succ_lt_succ hkl⟩
  | succ i ih =>
      have hl : 3 ≤ l := by omega
      obtain ⟨hle, hgap⟩ := ih
      have hd : X k (i + 2) < X l (i + 2) := by
        omega
      have h₁ := X_step hk (i + 1)
      have h₂ := X_step hl (i + 1)
      change X k (i + 3) + X k (i + 1) =
        k * X k (i + 2) at h₁
      change X l (i + 3) + X l (i + 1) =
        l * X l (i + 2) at h₂
      have h₃ := growth_aux hk hkl hd
      constructor
      · exact Nat.le_of_lt hd
      · change X k (i + 3) + X l (i + 2) <
          X l (i + 3) + X k (i + 2)
        omega

theorem X_base_lt {k l r : ℕ}
    (hk : 3 ≤ k) (hkl : k < l) (hr : 2 ≤ r) :
    X k r < X l r := by
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, r = i + 2 :=
    ⟨r - 2, by omega⟩
  obtain ⟨h₁, h₂⟩ := X_base_growth hk hkl i
  omega


theorem Q_symm {k a n : ℕ} (h : Q k a n) :
    Q k n a := by
  have he : k * a * n = k * n * a := by
    ac_rfl
  unfold Q at h ⊢
  rw [Nat.add_comm (n ^ 2) (a ^ 2), h, he]

theorem Q_product {k a n b : ℕ}
    (h : Q k a n) (hb : b + n = k * a) :
    a ^ 2 = b * n + 1 := by
  unfold Q at h
  rw [← hb, Nat.add_mul, sq_as_mul n] at h
  omega

theorem Q_flip {k a n b : ℕ}
    (h : Q k a n) (hb : b + n = k * a) :
    Q k b a := by
  have hp := Q_product h hb
  apply Q_symm
  unfold Q
  rw [hp, sq_as_mul b, ← hb,
      Nat.add_mul, Nat.mul_comm n b]
  omega

theorem X_invariant {k : ℕ} (hk : 3 ≤ k) (i : ℕ) :
    Q k (X k i) (X k (i + 1)) := by
  induction i with
  | zero =>
      simp [Q, X]
  | succ i ih =>
      exact Q_symm (Q_flip (Q_symm ih) (X_step hk i))

theorem Q_dvd {k a n : ℕ} (h : Q k a n) :
    n ∣ a ^ 2 - 1 := by
  refine ⟨k * a - n, ?_⟩
  unfold Q at h
  rw [Nat.mul_sub, Nat.mul_comm n (k * a),
      ← sq_as_mul n]
  omega

theorem Q_mem_A {k a n : ℕ}
    (ha : 0 < a) (han : a < n) (h : Q k a n) :
    a ∈ A n := by
  exact mem_A.mpr
    ⟨han, ha, Q_dvd h, Q_dvd (Q_symm h)⟩


theorem Q_ge_three {k a n : ℕ}
    (han : a + 1 < n) (hq : Q k a n) :
    3 ≤ k := by
  by_contra hbad
  have hk : k ≤ 2 := by omega
  obtain ⟨d, hd⟩ :=
    Nat.exists_eq_add_of_le (show a ≤ n by omega)
  have he : a + d = n := by omega
  have hd2 : 2 ≤ d := by omega
  have hs := Nat.mul_le_mul hd2 hd2
  have hm := Nat.mul_le_mul_right (a * n) hk
  have ht := shift_sq a d
  rw [he] at ht
  unfold Q at hq
  rw [sq_as_mul a, sq_as_mul n,
      Nat.mul_assoc k a n] at hq
  omega


theorem extract_Q {a n : ℕ} (hm : a ∈ M n) :
    ∃ k : ℕ, 3 ≤ k ∧ Q k a n := by
  obtain ⟨ha, _, han1⟩ := mem_M.mp hm
  obtain ⟨han, ha0, hd₁, hd₂⟩ := mem_A.mp ha
  obtain ⟨u, hu⟩ := hd₁
  obtain ⟨v, hv⟩ := hd₂
  have hn0 : 0 < n := Nat.lt_trans ha0 han
  have ha2 : 1 ≤ a ^ 2 := by
    rw [sq_as_mul a]
    exact Nat.mul_pos ha0 ha0
  have hn2 : 1 ≤ n ^ 2 := by
    rw [sq_as_mul n]
    exact Nat.mul_pos hn0 hn0
  have ea : a ^ 2 = n * u + 1 := by omega
  have en : n ^ 2 = a * v + 1 := by omega
  have hperm :
      (u * v) * (a * n) = (n * u) * (a * v) := by
    ac_rfl
  have hmul :
      a ^ 2 + n ^ 2 + (u * v) * (a * n) =
        a ^ 2 * n ^ 2 + 1 := by
    rw [hperm, ea, en]
    rw [Nat.mul_add (n * u + 1) (a * v) 1,
        Nat.add_mul (n * u) 1 (a * v),
        Nat.one_mul, Nat.mul_one]
    omega
  have he : (a * n) * (a * n) = a ^ 2 * n ^ 2 := by
    rw [sq_as_mul a, sq_as_mul n]
    ac_rfl
  have hq : Q (a * n - u * v) a n := by
    unfold Q
    rw [Nat.mul_assoc (a * n - u * v) a n,
        Nat.sub_mul, he]
    omega
  exact ⟨a * n - u * v, Q_ge_three han1 hq, hq⟩


theorem vieta_descent {k a n : ℕ}
    (hk : 3 ≤ k) (ha : 0 < a) (han : a < n)
    (hq : Q k a n) :
    ∃ i : ℕ, X k (i + 1) = a ∧ X k (i + 2) = n := by
  induction a using Nat.strongRecOn generalizing n with
  | ind a ih =>
      by_cases h1 : a = 1
      · subst a
        refine ⟨0, X_one k, ?_⟩
        change X k 2 = n
        rw [X_two]
        unfold Q at hq
        rw [Nat.mul_one k, sq_as_mul n] at hq
        have he : k * n = n * n := by omega
        exact Nat.eq_of_mul_eq_mul_right
          (show 0 < n by omega) he
      · have ha2 : 2 ≤ a := by omega
        have hs : 1 < a ^ 2 := by
          have hm := Nat.mul_le_mul ha2 ha2
          rw [sq_as_mul a]
          omega
        have hka : n < k * a := by
          by_contra hbad
          have hle : k * a ≤ n := by omega
          have hm := Nat.mul_le_mul_right n hle
          have he := hq
          unfold Q at he
          rw [sq_as_mul n] at he
          omega
        obtain ⟨b, hb⟩ :=
          Nat.exists_eq_add_of_le (Nat.le_of_lt hka)
        have hb' : b + n = k * a := by omega
        have hb0 : 0 < b := by omega
        have hba : b < a := by
          by_contra hbad
          have hle : a ≤ b := by omega
          have hp := Q_product hq hb'
          rw [sq_as_mul a] at hp
          have hm :=
            Nat.mul_le_mul hle (Nat.le_of_lt han)
          omega
        have hprev : Q k b a := Q_flip hq hb'
        obtain ⟨i, hi, hj⟩ :=
          ih b hba (n := a) hb0 hba hprev
        refine ⟨i + 1, hj, ?_⟩
        have hstep := X_step hk (i + 1)
        change X k (i + 3) + X k (i + 1) =
          k * X k (i + 2) at hstep
        rw [hi, hj] at hstep
        change X k (i + 3) = n
        omega


theorem mem_R {n k r : ℕ} :
    (k, r) ∈ R n ↔ 3 ≤ k ∧ 3 ≤ r ∧ X k r = n := by
  unfold R
  rw [Finset.mem_filter]
  constructor
  · intro h
    exact h.2
  · rintro ⟨hk, hr, he⟩
    have h₁ := X_index_bound hk r
    have h₂ := X_index_lt hk (show 2 < r by omega)
    rw [X_two] at h₂
    have hk' : k ∈ Finset.range (n + 1) :=
      Finset.mem_range.mpr (by omega)
    have hr' : r ∈ Finset.range (n + 1) :=
      Finset.mem_range.mpr (by omega)
    exact ⟨Finset.mem_product.mpr ⟨hk', hr'⟩,
      hk, hr, he⟩

theorem predecessor_ok {n k r : ℕ}
    (hp : (k, r) ∈ R n) :
    X k (r - 1) ∈ M n ∧ Q k (X k (r - 1)) n := by
  obtain ⟨hk, hr, he⟩ := mem_R.mp hp
  subst n
  obtain ⟨h₁, h₂⟩ := X_gap hk hr
  have hq := X_invariant hk (r - 1)
  rw [show r - 1 + 1 = r by omega] at hq
  have ha : 0 < X k (r - 1) := by omega
  have han : X k (r - 1) < X k r := by omega
  have him : X k (r - 1) + 1 < X k r := by omega
  exact ⟨mem_M.mpr
    ⟨Q_mem_A ha han hq, h₁, him⟩, hq⟩

theorem predecessor_surjective {n a : ℕ} (ha : a ∈ M n) :
    ∃ p ∈ R n, predecessor p = a := by
  obtain ⟨hma, ha1, _⟩ := mem_M.mp ha
  obtain ⟨han, ha0, _, _⟩ := mem_A.mp hma
  obtain ⟨k, hk, hq⟩ := extract_Q ha
  obtain ⟨i, hi, hj⟩ := vieta_descent hk ha0 han hq
  have hi0 : 0 < i := by
    by_contra hbad
    have hi' : i = 0 := by omega
    subst i
    change X k 1 = a at hi
    rw [X_one] at hi
    omega
  refine ⟨(k, i + 2), mem_R.mpr ⟨hk, by omega, hj⟩, ?_⟩
  change X k (i + 2 - 1) = a
  rw [show i + 2 - 1 = i + 1 by omega]
  exact hi

theorem Q_parameter_unique {k l a n : ℕ}
    (ha : 0 < a) (hn : 0 < n)
    (h₁ : Q k a n) (h₂ : Q l a n) :
    k = l := by
  unfold Q at h₁ h₂
  have he : k * a * n = l * a * n :=
    Nat.add_right_cancel (h₁.symm.trans h₂)
  exact Nat.eq_of_mul_eq_mul_right ha
    (Nat.eq_of_mul_eq_mul_right hn he)

theorem predecessor_injective {n : ℕ} {p q : ℕ × ℕ}
    (hp : p ∈ R n) (hq : q ∈ R n)
    (he : predecessor p = predecessor q) :
    p = q := by
  rcases p with ⟨u, r⟩
  rcases q with ⟨v, s⟩
  change X u (r - 1) = X v (s - 1) at he
  obtain ⟨hm, hqu⟩ := predecessor_ok hp
  have hqv := (predecessor_ok hq).2
  rw [← he] at hqv
  obtain ⟨_, ha, han⟩ := mem_M.mp hm
  have ha0 : 0 < X u (r - 1) := by omega
  have hn0 : 0 < n := by omega
  have huv : u = v :=
    Q_parameter_unique ha0 hn0 hqu hqv
  subst v
  obtain ⟨hu, _, hr⟩ := mem_R.mp hp
  obtain ⟨_, _, hs⟩ := mem_R.mp hq
  have hrs : r = s := by
    rcases lt_trichotomy r s with h | h | h
    · have ht := X_index_lt hu h
      omega
    · exact h
    · have ht := X_index_lt hu h
      omega
  subst s
  rfl


theorem card_representations (n : ℕ) :
    (R n).card = (M n).card := by
  apply Finset.card_bij (fun p _ => predecessor p)
  · intro p hp
    rcases p with ⟨k, r⟩
    exact (predecessor_ok hp).1
  · intro p hp q hq he
    exact predecessor_injective hp hq he
  · intro a ha
    obtain ⟨p, hp, he⟩ := predecessor_surjective ha
    exact ⟨p, hp, he⟩

theorem endpoints {n : ℕ} (hn : 3 ≤ n) :
    1 ∈ A n ∧ n - 1 ∈ A n := by
  constructor
  · apply Q_mem_A (k := n) (a := 1) (n := n)
      (by omega) (by omega)
    unfold Q
    rw [sq_as_mul n, Nat.mul_one n]
    exact Nat.add_comm 1 (n * n)
  · apply Q_mem_A (k := 2) (a := n - 1) (n := n)
      (by omega) (by omega)
    unfold Q
    have he := shift_sq (n - 1) 1
    rw [show n - 1 + 1 = n by omega] at he
    rw [sq_as_mul (n - 1), sq_as_mul n,
        Nat.mul_assoc 2 (n - 1) n]
    exact he


theorem card_formula {n : ℕ} (hn : 3 ≤ n) :
    (A n).card = 2 + (R n).card := by
  obtain ⟨h₁, h₂⟩ := endpoints hn
  have he : A n = insert 1 (insert (n - 1) (M n)) := by
    apply Finset.ext
    intro a
    rw [Finset.mem_insert, Finset.mem_insert, mem_M]
    constructor
    · intro ha
      obtain ⟨han, ha0, _, _⟩ := mem_A.mp ha
      by_cases h : a = 1
      · exact Or.inl h
      · by_cases h' : a = n - 1
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr ⟨ha, by omega, by omega⟩)
    · intro h
      rcases h with h | h | h
      · rw [h]
        exact h₁
      · rw [h]
        exact h₂
      · exact h.1
  have hm₁ : 1 ∉ M n := by
    intro h
    exact Nat.lt_irrefl 1 (mem_M.mp h).2.1
  have hm₂ : n - 1 ∉ M n := by
    intro h
    have ht := (mem_M.mp h).2.2
    omega
  have hne : 1 ∉ insert (n - 1) (M n) := by
    rw [Finset.mem_insert]
    intro h
    rcases h with h | h
    · omega
    · exact hm₁ h
  rw [he, Finset.card_insert_of_notMem hne,
      Finset.card_insert_of_notMem hm₂,
      card_representations]
  omega


theorem card_bound_iff (n : ℕ) :
    (A n).card ≤ 3 ↔
      ∀ p ∈ R n, ∀ q ∈ R n, p = q := by
  constructor
  · intro h p hp q hq
    rcases p with ⟨k, r⟩
    obtain ⟨hk, hr, he⟩ := mem_R.mp hp
    have hb := X_index_bound hk r
    have hn : 3 ≤ n := by omega
    rw [card_formula hn] at h
    by_contra hne
    have hsub : ({(k, r), q} : Finset (ℕ × ℕ)) ⊆ R n := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz
      · rw [hz]
        exact hp
      · rw [hz]
        exact hq
    have hc := Finset.card_le_card hsub
    have hnmem : (k, r) ∉ ({q} : Finset (ℕ × ℕ)) := by
      simpa only [Finset.mem_singleton] using hne
    rw [Finset.card_insert_of_notMem hnmem,
        Finset.card_singleton] at hc
    omega
  · intro h
    by_cases hn : 3 ≤ n
    · rw [card_formula hn]
      by_cases hex : ∃ p, p ∈ R n
      · obtain ⟨p, hp⟩ := hex
        have hsub : R n ⊆ ({p} : Finset (ℕ × ℕ)) := by
          intro q hq
          exact Finset.mem_singleton.mpr (h q hq p hp)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_singleton] at hc
        omega
      · have hempty : R n = ∅ := by
          apply Finset.ext
          intro p
          have hp : p ∉ R n := fun hmem => hex ⟨p, hmem⟩
          simp [hp]
        rw [hempty, Finset.card_empty]
        omega
    · have hsub : A n ⊆ Finset.range n := by
        intro a ha
        exact Finset.mem_range.mpr (mem_A.mp ha).1
      have hc := Finset.card_le_card hsub
      rw [Finset.card_range] at hc
      omega


theorem card_A_le_three_iff :
    (∀ n : ℕ, (A n).card ≤ 3) ↔
    (∀ u v r s : ℕ,
      3 ≤ u → 3 ≤ v → 3 ≤ r → r < s →
      X u r ≠ X v s) := by
  constructor
  · intro h u v r s hu hv hr hrs he
    have hp : (u, r) ∈ R (X v s) :=
      mem_R.mpr ⟨hu, hr, he⟩
    have hq : (v, s) ∈ R (X v s) :=
      mem_R.mpr ⟨hv, by omega, rfl⟩
    have ep := (card_bound_iff (X v s)).mp
      (h (X v s)) (u, r) hp (v, s) hq
    have e : r = s := congrArg Prod.snd ep
    omega
  · intro h n
    apply (card_bound_iff n).mpr
    intro p hp q hq
    rcases p with ⟨u, r⟩
    rcases q with ⟨v, s⟩
    obtain ⟨hu, hr, er⟩ := mem_R.mp hp
    obtain ⟨hv, hs, es⟩ := mem_R.mp hq
    have e : X u r = X v s := er.trans es.symm
    rcases lt_trichotomy r s with hrs | hrs | hrs
    · exact False.elim (h u v r s hu hv hr hrs e)
    · subst s
      have huv : u = v := by
        rcases lt_trichotomy u v with hlt | heq | hgt
        · have ht := X_base_lt hu hlt (show 2 ≤ r by omega)
          omega
        · exact heq
        · have ht := X_base_lt hv hgt (show 2 ≤ r by omega)
          omega
      subst v
      rfl
    · exact False.elim (h v u s r hv hu hs hrs e.symm)


theorem X_cross {v : ℕ} (hv : 3 ≤ v) (a b : ℕ) :
    X v (a + 2) * X v (b + 1) +
      X v a * X v (b + 1) =
    X v (a + 1) * X v (b + 2) +
      X v (a + 1) * X v b := by
  rw [← Nat.add_mul, ← Nat.mul_add,
      X_step hv a, X_step hv b]
  ac_rfl

theorem X_add {v : ℕ} (hv : 3 ≤ v) (a b : ℕ) :
    X v (a + b + 1) + X v a * X v b =
      X v (a + 1) * X v (b + 1) := by
  induction a generalizing b with
  | zero =>
      simp [X]
  | succ a ih =>
      have h := ih (b + 1)
      rw [show a + (b + 1) + 1 =
        a.succ + b + 1 by omega] at h
      change X v (a.succ + b + 1) +
        X v a * X v (b + 1) =
        X v (a + 1) * X v (b + 2) at h
      have hc := X_cross hv a b
      change X v (a.succ + b + 1) +
        X v (a + 1) * X v b =
        X v (a + 2) * X v (b + 1)
      omega

theorem X_sub {v : ℕ} (hv : 3 ≤ v) (a b : ℕ) :
    X v (a + b) * X v (b + 1) =
      X v (a + b + 1) * X v b + X v a := by
  induction b with
  | zero =>
      simp [X]
  | succ b ih =>
      have hc := X_cross hv (a + b) b
      change X v (a + b + 1) * X v (b + 2) =
        X v (a + b + 2) * X v (b + 1) + X v a
      omega


theorem square_factor {a b z : ℕ}
    (he : a * b = z * z) (hg : Nat.gcd a b = 1) :
    ∃ w : ℕ, a = w * w := by
  let g := Nat.gcd a z
  have ha : g ∣ a := Nat.gcd_dvd_left a z
  have hz : g ∣ z := Nat.gcd_dvd_right a z
  have h₁ : g * g ∣ a * a := Nat.mul_dvd_mul ha ha
  have h₂ : g * g ∣ a * b := by
    rw [he]
    exact Nat.mul_dvd_mul hz hz
  have h₃ : g * g ∣ a := by
    have h := Nat.dvd_gcd h₁ h₂
    rw [Nat.gcd_mul_left, hg, Nat.mul_one] at h
    exact h
  have h₄ : a ∣ z * z := by
    rw [← he]
    exact ⟨b, rfl⟩
  have h₅ : a ∣ z * a := by
    exact ⟨z, Nat.mul_comm z a⟩
  have h₆ : a ∣ z * g := by
    have h := Nat.dvd_gcd h₅ h₄
    rw [Nat.gcd_mul_left] at h
    exact h
  have h₇ : a ∣ g * a := by
    exact ⟨g, Nat.mul_comm g a⟩
  have h₈ : a ∣ g * z := by
    rw [Nat.mul_comm g z]
    exact h₆
  have h₉ : a ∣ g * g := by
    have h := Nat.dvd_gcd h₇ h₈
    rw [Nat.gcd_mul_left] at h
    exact h
  exact ⟨g, Nat.dvd_antisymm h₉ h₃⟩

theorem dvd_cancel_add {g a b : ℕ}
    (ha : g ∣ a) (hab : g ∣ a + b) :
    g ∣ b := by
  have h := Nat.dvd_sub hab ha
  rw [show a + b - a = b by omega] at h
  exact h


theorem odd_index_coprime_aux {v g : ℕ}
    (hv : 3 ≤ v) (hg : g ∣ v) (i : ℕ)
    (hi : g ∣ X v (i * 2 + 1)) :
    g ∣ 1 := by
  induction i with
  | zero =>
      simpa [X] using hi
  | succ i ih =>
      apply ih
      rw [show i.succ * 2 + 1 =
        i * 2 + 1 + 2 by omega] at hi
      have hstep := X_step hv (i * 2 + 1)
      have hmul : g ∣ v * X v (i * 2 + 1 + 1) :=
        Nat.dvd_trans hg ⟨X v (i * 2 + 1 + 1), rfl⟩
      rw [← hstep] at hmul
      exact dvd_cancel_add hi hmul


theorem factors_coprime {v i a : ℕ}
    (hv : 3 ≤ v)
    (ha : X v (i * 2 + 3) = a + X v (i * 2 + 1)) :
    Nat.gcd a (X v (i * 2 + 3)) = 1 := by
  let g := Nat.gcd a (X v (i * 2 + 3))
  have hga : g ∣ a := Nat.gcd_dvd_left _ _
  have hgU : g ∣ X v (i * 2 + 3) := Nat.gcd_dvd_right _ _
  have hgW : g ∣ X v (i * 2 + 1) := by
    have h := hgU
    rw [ha] at h
    exact dvd_cancel_add hga h
  have hd := X_sub hv 2 (i * 2 + 1)
  rw [show 2 + (i * 2 + 1) = i * 2 + 3 by omega,
      X_two] at hd
  have hleft :
      g ∣ X v (i * 2 + 3) * X v (i * 2 + 1 + 1) :=
    Nat.dvd_trans hgU ⟨X v (i * 2 + 1 + 1), rfl⟩
  have hright :
      g ∣ X v (i * 2 + 3 + 1) * X v (i * 2 + 1) :=
    Nat.dvd_trans hgW
      ⟨X v (i * 2 + 3 + 1),
        Nat.mul_comm (X v (i * 2 + 3 + 1))
          (X v (i * 2 + 1))⟩
  rw [hd] at hleft
  have hgv : g ∣ v := dvd_cancel_add hright hleft
  have hg1 : g ∣ 1 :=
    odd_index_coprime_aux hv hgv i hgW
  exact Nat.dvd_antisymm hg1 (Nat.one_dvd _)


theorem square_forcing_factors {v : ℕ}
    (hv : 3 ≤ v) (i : ℕ) :
    ∃ x a : ℕ,
      X v (i * 2 + 3) = a + X v (i * 2 + 1) ∧
      a + 2 = x * x ∧
      X v ((i + 1) * 4 + 1) + 1 =
        a * X v (i * 2 + 3) := by
  have hxlt := X_index_lt hv (show i < i + 2 by omega)
  obtain ⟨x, hx'⟩ :=
    Nat.exists_eq_add_of_le (Nat.le_of_lt hxlt)
  have hx : X v (i + 2) = X v i + x := by omega
  have halt := X_index_lt hv
    (show i * 2 + 1 < i * 2 + 3 by omega)
  obtain ⟨a, ha'⟩ :=
    Nat.exists_eq_add_of_le (Nat.le_of_lt halt)
  have ha : X v (i * 2 + 3) =
      a + X v (i * 2 + 1) := by omega
  refine ⟨x, a, ha, ?_, ?_⟩
  · have p := X_add hv (i + 1) (i + 1)
    rw [show i + 1 + (i + 1) + 1 =
      i * 2 + 3 by omega] at p
    have q := X_add hv i i
    rw [show i + i + 1 = i * 2 + 1 by omega] at q
    have d := X_sub hv 1 i
    rw [show 1 + i = i + 1 by omega, X_one] at d
    change X v (i * 2 + 3) +
      X v (i + 1) * X v (i + 1) =
      X v (i + 2) * X v (i + 2) at p
    change X v (i + 1) * X v (i + 1) =
      X v (i + 2) * X v i + 1 at d
    have e := shift_sq (X v i) x
    rw [← hx,
        Nat.mul_comm (X v i) (X v (i + 2))] at e
    omega
  · have p := X_add hv (i * 2 + 2) (i * 2 + 2)
    rw [show i * 2 + 2 + (i * 2 + 2) + 1 =
      (i + 1) * 4 + 1 by omega] at p
    have q := X_sub hv 1 (i * 2 + 1)
    rw [show 1 + (i * 2 + 1) = i * 2 + 2 by omega,
        X_one] at q
    change X v ((i + 1) * 4 + 1) +
      X v (i * 2 + 2) * X v (i * 2 + 2) =
      X v (i * 2 + 3) * X v (i * 2 + 3) at p
    change X v (i * 2 + 2) * X v (i * 2 + 2) =
      X v (i * 2 + 3) * X v (i * 2 + 1) + 1 at q
    have hm :
        X v (i * 2 + 3) * X v (i * 2 + 3) =
          (a + X v (i * 2 + 1)) * X v (i * 2 + 3) :=
      congrArg (fun z : ℕ => z * X v (i * 2 + 3)) ha
    rw [Nat.add_mul,
        Nat.mul_comm (X v (i * 2 + 1))
          (X v (i * 2 + 3))] at hm
    omega

theorem no_square_gap_two (x w : ℕ) :
    x * x ≠ w * w + 2 := by
  intro he
  have hlt : w < x := by
    by_contra hbad
    have hle : x ≤ w := by omega
    have hm := Nat.mul_le_mul hle hle
    omega
  have hle : w + 1 ≤ x := by omega
  have hm := Nat.mul_le_mul hle hle
  rw [Nat.add_mul w 1 (w + 1),
      Nat.one_mul,
      Nat.mul_add w w 1,
      Nat.mul_one] at hm
  have hw : w = 0 := by omega
  subst w
  have hx : x * x = 2 := by
    simpa using he
  by_cases h : x ≤ 1
  · have hu := Nat.mul_le_mul h h
    omega
  · have hl : 2 ≤ x := by omega
    have hu := Nat.mul_le_mul hl hl
    omega


theorem no_collision_3_4s1
    (u v s : ℕ) (hu : 3 ≤ u) (hv : 3 ≤ v) (hs : 1 ≤ s) :
    X u 3 ≠ X v (4 * s + 1) := by
  intro he
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, s = i + 1 :=
    ⟨s - 1, by omega⟩
  rw [show 4 * (i + 1) + 1 =
    (i + 1) * 4 + 1 by omega] at he
  obtain ⟨x, a, ha, hx, hf⟩ :=
    square_forcing_factors hv i
  have hg : Nat.gcd a (X v (i * 2 + 3)) = 1 :=
    factors_coprime hv ha
  have h3 := X_step hu 1
  change X u 3 + X u 1 = u * X u 2 at h3
  rw [X_one, X_two, he] at h3
  have hsq : a * X v (i * 2 + 3) = u * u :=
    hf.symm.trans h3
  obtain ⟨w, hw⟩ := square_factor hsq hg
  rw [hw] at hx
  exact no_square_gap_two x w hx.symm


theorem sharp_example :
    (A 8).card = 3 ∧ (M 8).card = 1 := by
  decide

theorem sharp_representation :
    X 3 3 = 8 ∧ X 3 2 = 3 ∧ 3 ∈ M 8 := by
  decide

theorem lower_bound_on_uniform_constant (C : ℕ)
    (h : ∀ n : ℕ, (A n).card ≤ C) :
    3 ≤ C := by
  have hc := h 8
  rw [sharp_example.1] at hc
  exact hc

theorem sharp_eight_and_uniform_lower_bound :
    (A 8).card = 3 ∧ ∀ C : ℕ, (∀ n : ℕ, (A n).card ≤ C) → 3 ≤ C :=
  ⟨sharp_example.1, lower_bound_on_uniform_constant⟩

end SquareRootsUnityChains
