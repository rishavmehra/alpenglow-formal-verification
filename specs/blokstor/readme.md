# Blokstor Block Storage Math and Example

In simple Words:
- Every block is divided into slices, and each slice has 64 shreds.  
- A node only needs any 32 valid shreds per slice to rebuild it.  
- A block is stored only when all slices are complete.  
- If shreds are missing, the node asks peers for repairs until enough are collected.  
- This guarantees block reconstruction and storage, even with partial or delayed data. 


## Math for Blokstor Block Storage and Repair

### Definitions (from Whitepaper)
- Data shreds per slice: 32
- Coding shreds per slice: 64 (total possible per slice)
- Slices per block: k (depends on block size; typically k = 4)
- Slice reconstruction rule: A node needs **any 32 unique, valid shreds** (data or coding) for that slice.

### 1. Slice Completion Condition
A node `n` can reconstruct slice `t` of slot `s` if:

```
count(shreds[n][s][t]) >= 32
```

Where:
- `shreds[n][s][t]` = set of valid shreds received by node `n` for slice `t` of slot `s`.
- Each shred has a unique index `i` and must pass the Merkle proof check (Definition 10).


### 2. Block Completion Condition
A node can reconstruct block `b` for slot `s` only if **all slices are complete**:

```
for all t in [1..k]:
    count(shreds[n][s][t]) >= 32
```

Once satisfied, block `b` is stored in Blokstor.

### 3. Repair Condition
If a slice is incomplete:

```
count(shreds[n][s][t]) < 32
```

The node issues `repairRequests` to peers.  
As soon as enough shreds are collected to reach 32, the slice can be reconstructed.

### 4. Uniqueness
Blokstor **never stores more than one block per slot index (s).**

## Worked Example (whitepaper-aligned) 
I used the value from **Table 10** from the Whitepaper

**Setup:**
- Block `b` at slot 5  
- Block has k = 4 slices  
- Node = v3  

### Step 1: Initial Shreds Received
- Slice 1: Shreds 1–32 received → complete  
  ```
  count(shreds[v3][1]) = 32
  ```
- Slice 2: Shreds 1–29 received → incomplete  
  ```
  count(shreds[v3][2]) = 29 < 32
  ```
- Slice 3: Shreds 1–32 received → complete  
- Slice 4: Shreds 1–32 received → complete  

### Step 2: Repair
- Block cannot be reconstructed yet (slice 2 incomplete).  
- Node v3 requests 3 more shreds for slice 2.  
- After repair:  
  ```
  count(shreds[v3][2]) = 32
  ```

### Step 3: Block Completion Check
Now, for all slices:

```
for all t in [1..4]:
    count(shreds[v3][t]) = 32
```

✅ Condition holds → Block `b` at slot 5 is **complete and stored**.
